import UV.ClosedReturnDirichletPaths
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-! A path escaping a small radial neighborhood during the first short
interval. Only deterministic-time increments and trajectory continuity enter. -/
noncomputable section
namespace UV.ClosedReturn
open MeasureTheory ProbabilityTheory Set Filter Real UV.OpticalPairVolume
open scoped Topology ENNReal NNReal
open private first_exit_budget from UV.ClosedReturnDirichletPaths
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem negative_half (v : ℝ≥0) : (gaussianReal 0 v).real (Iio 0) ≤ 1/2 := by
  let μ := gaussianReal 0 v
  have sym : μ.map Neg.neg=μ := by simpa [μ] using gaussianReal_map_neg (μ:=(0:ℝ)) (v:=v)
  have eq : μ.real (Iio 0)=μ.real (Ioi 0) := by
    conv_lhs => rw [←sym,map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1; ext x; simp
  have h := measureReal_add_measureReal_compl (μ:=μ) (measurableSet_Iio (a:=(0:ℝ)))
  have sub := measureReal_mono (μ:=μ) (show Ioi (0:ℝ) ⊆ (Iio 0)ᶜ from fun _ hx h => (not_lt_of_ge (mem_Ioi.mp hx).le) (mem_Iio.mp h))
  rw [measureReal_univ_eq_one,eq] at h
  linarith

private theorem terminal_tail (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω→ℝ} {b T : ℝ}
    (hb : 0<b) (hT : 0<T) (law : P.map X=gaussianReal 0 (2*T).toNNReal) :
    P.real {ω | b≤X ω} ≤ exp (-(b^2/(4*T))) := by
  let t := b/(2*T)
  have mg := mgf_gaussianReal law t
  rw [Real.coe_toNNReal _ (by positivity),zero_mul,zero_add] at mg
  have h := measure_ge_le_exp_mul_mgf (μ:=P) b (show 0≤t by dsimp [t]; positivity)
    (mgf_pos_iff.mp (mg ▸ exp_pos _))
  rw [mg,←exp_add] at h
  refine h.trans_eq ?_
  congr 1; dsimp [t]; field_simp; ring

/-- A variance-two Gaussian displacement exceeds b somewhere on [0,T]
with probability at most twice its Gaussian Chernoff tail at the endpoint.
The estimate is one-sided, which is sufficient for exiting above 2b when
starting at depth b. -/
theorem gaussian_upcrossing (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ→ℝ)
    (mx : ∀ t, Measurable (fun ω => X ω t)) {T b : ℝ} (hT : 0<T) (hb : 0<b)
    (paths : ∀ ω, ContinuousOn (X ω) (Icc 0 T))
    (terminal : P.map (fun ω => X ω T)=gaussianReal 0 (2*T).toNNReal)
    (increments : ∀ n>0, ∀ j<n,
      let past := fun ω (i : Fin (j+1)) => X ω (sampleTime T n i)
      let Δ := fun ω => X ω T-X ω (sampleTime T n j)
      IndepFun past Δ P ∧ P.map Δ=gaussianReal 0 (2*(T-sampleTime T n j)).toNNReal) :
    P.real {ω | ∃ t∈Icc 0 T, b<X ω t} ≤ 2*exp (-(b^2/(4*T))) := by
  classical
  let F := fun ω t => b+max 0 (X ω t)
  have lim := sampled_mass_limit P (X:=F) (fun t => measurable_const.add (measurable_const.max (mx t)))
    hT (fun ω => continuousOn_const.add (continuousOn_const.sup (paths ω))) b
  let B := {ω | X ω T < b}
  have mB : MeasurableSet B := measurableSet_lt (mx T) measurable_const
  have tail := terminal_tail P hb hT terminal
  have complB : Bᶜ={ω | b≤X ω T} := by ext; simp [B]
  have hB := measureReal_add_measureReal_compl (μ:=P) mB
  rw [measureReal_univ_eq_one,complB] at hB
  have budget : ∀ᶠ n in atTop, 1-2*exp (-(b^2/(4*T))) ≤ P.real (sampledEvent F T b n) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let grid := fun j ω => X ω (sampleTime T n j)
    let A := fun j => {ω | ∀ i<j, grid i ω≤b}
    have ms (j) : MeasurableSet (A j) := by
      simp only [A,setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le (mx _) measurable_const
    have decr (j) : A (j+1)⊆A j := fun _ h i hi => h i (by omega)
    have est := first_exit_budget P A (by ext; simp [A]) ms decr B mB (1/2) (n+1) (by
      intro j hj
      let C := {v : Fin (j+1)→ℝ | (∀ i : Fin j, v i.castSucc≤b) ∧ b<v (Fin.last j)}
      have mC : MeasurableSet C := by
        simp only [C,setOf_and,setOf_forall]
        exact (MeasurableSet.iInter fun i : Fin j => measurableSet_le (measurable_pi_apply i.castSucc) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_pi_apply _))
      let past := fun ω (i : Fin (j+1)) => grid i ω
      have eq : past ⁻¹' C = A j \ A (j+1) := by
        ext ω
        change ((∀ i : Fin j, grid i ω≤b) ∧ b<grid j ω) ↔ _
        constructor
        · intro ⟨a,c⟩; exact ⟨fun i hi => a ⟨i,hi⟩,fun h => (not_le_of_gt c) (h j (by omega))⟩
        · intro ⟨a,c⟩
          refine ⟨fun i => a i i.isLt,?_⟩
          by_contra! lo
          exact c (fun i hi => by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl; exact a i h; exact lo)
      have crop (ω) (h : ω∈A j \ A (j+1)) : b<grid j ω := (show ω∈past ⁻¹' C from eq.symm ▸ h).2
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · let Δ := fun ω => X ω T-grid j ω
        have inc := increments n (by omega) j lt
        have neg : P.real (Δ ⁻¹' Iio 0) ≤ 1/2 := by
          rw [←map_measureReal_apply ((mx T).sub (mx _)) measurableSet_Iio,inc.2]
          exact negative_half _
        have indep := (indepFun_iff_measure_inter_preimage_eq_mul.mp inc.1) C (Iio 0) mC measurableSet_Iio
        have prod := congrArg ENNReal.toReal indep
        change (P (_ ∩ Δ ⁻¹' Iio 0)).toReal = (P (past ⁻¹' C)*P (Δ ⁻¹' Iio 0)).toReal at prod
        rw [eq,ENNReal.toReal_mul] at prod
        have sub : (A j \ A (j+1)) ∩ B ⊆ (A j \ A (j+1)) ∩ Δ ⁻¹' Iio 0 := by
          rintro ω ⟨hit,bt⟩
          exact ⟨hit,sub_neg.mpr ((show X ω T<b from bt).trans (crop ω hit))⟩
        exact (measureReal_mono (μ:=P) sub).trans ((le_of_eq prod).trans
          (by simpa only [mul_comm (1/2:ℝ)] using mul_le_mul_of_nonneg_left neg (measureReal_nonneg (μ:=P) (s:=A j \ A (j+1)))))
      · have last : sampleTime T j j=T := by unfold sampleTime; field_simp
        have empty : (A j \ A (j+1)) ∩ B=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr; rintro ω ⟨hit,endp⟩
          have high := crop ω hit; dsimp [grid] at high; rw [last] at high
          exact high.not_gt (show X ω T<b from endp)
        rw [empty,measureReal_empty]; positivity)
    have subset := measureReal_mono (μ:=P) (inter_subset_left (s:=A (n+1)) (t:=B))
    have eq : sampledEvent F T b n = A (n+1) := by
      ext ω
      constructor
      · intro h i hi; have lo := (h i (by omega)).2; dsimp [F] at lo
        change X ω (sampleTime T n i) ≤ b; linarith [le_max_right 0 (X ω (sampleTime T n i))]
      · intro h i hi
        have lo := h i (by omega : i<n+1)
        refine ⟨by dsimp [F]; linarith [le_max_left 0 (X ω (sampleTime T n i))],?_⟩
        change b+max 0 (grid i ω)≤2*b; linarith [max_le hb.le lo]
    rw [eq]; linarith only [subset,est,hB,tail]
  have all := ge_of_tendsto lim.2 budget
  have ceq : (confinedEvent F T b)ᶜ={ω | ∃ t∈Icc 0 T, b<X ω t} := by
    ext ω
    change (¬∀ t∈Icc 0 T, b+max 0 (X ω t) ∈ Icc b (2*b)) ↔ _
    simp only [mem_Icc,le_add_iff_nonneg_right,le_max_iff,le_refl,true_or,true_and,
      show ∀ v : ℝ, b+max 0 v≤2*b ↔ v≤b by intro v; rw [show 2*b=b+b by ring,add_le_add_iff_left,max_le_iff]; simp [hb.le]]
    push_neg; rfl
  rw [←ceq,measureReal_compl lim.1,measureReal_univ_eq_one]; linarith

end UV.ClosedReturn

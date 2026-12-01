import UV.ClosedReturnKilledHeat
import UV.OpticalVolumeConfinement

/-! A second route to the killed transition. It uses Gaussian transitions
only at deterministic mesh times and continuity of paths. -/
noncomputable section
namespace UV.ClosedReturn
open MeasureTheory MeasureTheory.Measure Real Set Filter UV.SeamResummed UV.OpticalPairVolume
open scoped Topology ENNReal
open private UV.SeamResummed.five_gaussian_int from UV.SeamResummedGaussian
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The first j sample points have stayed in the ball of radius 3/4. -/
def prefixWindow (X : ℕ → Ω → FiveSpace) (j : ℕ) : Set Ω :=
  {ω | ∀ i < j, ‖X i ω‖≤3/4}

private theorem prefix_measurable {X : ℕ → Ω → FiveSpace} (mx : ∀ i, Measurable (X i)) (j : ℕ) :
    MeasurableSet (prefixWindow X j) := by
  have eq : prefixWindow X j = ⋂ i : ℕ, ⋂ (_ : i<j), {ω | ‖X i ω‖≤3/4} := by ext; simp [prefixWindow]
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le (mx i).norm measurable_const

/-- Total probability lost through first exits is charged once per path.
The estimate is independent of the number of mesh points. -/
private theorem first_exit_budget (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (init : A 0=univ) (meas : ∀ j, MeasurableSet (A j)) (decr : ∀ j, A (j+1)⊆A j)
    (B : Set Ω) (mB : MeasurableSet B) (C : ℝ) (n : ℕ)
    (step : ∀ j<n, P.real ((A j \ A (j+1)) ∩ B) ≤ C*P.real (A j \ A (j+1))) :
    P.real B - C*(1-P.real (A n)) ≤ P.real (A n ∩ B) := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    have prev := ih fun j hj => step j (by omega)
    have cur := step n (by omega)
    have eq : (A n \ A (n+1)) ∩ B = (A n ∩ B) \ (A (n+1) ∩ B) := by ext; simp; tauto
    rw [eq,measureReal_diff (inter_subset_inter_left B (decr n)) ((meas _).inter mB),
      measureReal_diff (decr n) (meas _)] at cur
    linarith

omit [MeasurableSpace Ω] in
private theorem integral_distant {X : ℕ → Ω → FiveSpace} {B : Set FiveSpace} (mB : MeasurableSet B)
    (inner : ∀ y ∈ B, ‖y‖≤1/4) (finite : volume B ≠ ⊤) {s : ℝ} (hs : 0<s)
    {j : ℕ} {ω : Ω} (hit : ω ∈ prefixWindow X j \ prefixWindow X (j+1)) :
    (∫ y in B, fiveHeatDensity s (X j ω) y) ≤ volume.real B*(384/heatConstant) := by
  have far : 3/4 < ‖X j ω‖ := by
    by_contra! h
    exact hit.2 (fun i hi => by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl; exact hit.1 i hlt; exact h)
  have cap (y) (hy : y∈B) : fiveHeatDensity s (X j ω) y ≤ 384/heatConstant := by
    apply distant_density_upper hs
    have tri := norm_sub_le y (y-X j ω)
    rw [sub_sub_cancel] at tri
    linarith [inner y hy]
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using finite.lt_top⟩
  have ik : IntegrableOn (fiveHeatDensity s (X j ω)) B := (integrable_const (384/heatConstant)).mono'
    (by unfold fiveHeatDensity; fun_prop) (by
      filter_upwards [ae_restrict_mem mB] with y hy
      rw [Real.norm_of_nonneg (by unfold fiveHeatDensity; positivity)]
      exact cap y hy)
  simpa only [setIntegral_const,smul_eq_mul] using
    setIntegral_mono_on ik (integrable_const (384/heatConstant)) mB cap

/-- The continuous path can be killed on leaving a strictly smaller ball.
A deterministic-time Gaussian transition identity on the first-exit
cylinders suffices for a volume minorant at every central endpoint set. -/
theorem confined_transition_lower (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ → FiveSpace)
    (mx : ∀ t, Measurable (fun ω => X ω t)) {T a : ℝ} (hT : 0<T)
    (path : ∀ ω, ContinuousOn (X ω) (Icc 0 T))
    (ha : 0<a) (cap : a≤1/16) (time : 2*sqrt T ∈ Icc a (2*a))
    (start : FiveSpace) (near : ‖start‖≤a/2) (B : Set FiveSpace) (mB : MeasurableSet B)
    (inside : ∀ y∈B, ‖y‖≤a/2) (finite : volume B≠⊤)
    (terminal : P.real ((fun ω => X ω T) ⁻¹' B) = ∫ y in B, fiveHeatDensity (2*sqrt T) start y)
    (transition : ∀ n>0, ∀ j<n,
      let grid := fun i ω => X ω (sampleTime T n i)
      let hit := prefixWindow grid j \ prefixWindow grid (j+1)
      P.real (hit ∩ ((fun ω => X ω T) ⁻¹' B)) =
        ∫ ω in hit, ∫ y in B, fiveHeatDensity (2*sqrt (T-sampleTime T n j)) (grid j ω) y ∂volume ∂P) :
    volume.real B*(384/heatConstant) ≤
      P.real ({ω | ∀ t ∈ Icc 0 T, ‖X ω t‖≤3/4} ∩ ((fun ω => X ω T) ⁻¹' B)) := by
  let E := (fun ω => X ω T) ⁻¹' B
  have me : MeasurableSet E := mx T mB
  have ip : 0<heatConstant := by unfold heatConstant; positivity
  let C := volume.real B*(384/heatConstant)
  have c₀ : 0≤C := mul_nonneg measureReal_nonneg (div_nonneg (by norm_num) ip.le)
  have two : 2*C ≤ P.real E := by
    haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using finite.lt_top⟩
    have mass : IntegrableOn (fiveHeatDensity (2*sqrt T) start) B := by
      exact (UV.SeamResummed.five_gaussian_int (by positivity) start).1.integrableOn
    have bd := setIntegral_mono_on (integrable_const (768/heatConstant)) mass mB
      (fun y hy => central_density_lower ha cap time near (inside y hy))
    rw [setIntegral_const,smul_eq_mul] at bd
    rw [terminal]
    convert bd using 1
    dsimp [C]; ring
  let F := fun ω t => 3/4+‖X ω t‖
  have lim := (sampled_mass_limit (P.restrict E) (X:=F) (fun t => measurable_const.add (mx t).norm)
    hT (fun ω => continuousOn_const.add (path ω).norm) (3/4)).2
  have approx : ∀ᶠ n in atTop, C ≤ (P.restrict E).real (sampledEvent F T (3/4) n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let grid := fun i ω => X ω (sampleTime T n i)
    let A := prefixWindow grid
    have ms := prefix_measurable (X:=grid) (fun i => mx _)
    have decr (j) : A (j+1)⊆A j := fun _ h i hi => h i (by omega)
    have bud := first_exit_budget P A (by ext; simp [A,prefixWindow]) ms decr E me C n (by
      intro j hj
      rw [transition n hn j hj]
      let hit := A j \ A (j+1)
      have mH := (ms j).diff (ms (j+1))
      have remain : 0< T-sampleTime T n j := by
        have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
        unfold sampleTime
        rw [sub_pos,div_lt_iff₀ np]; exact mul_lt_mul_of_pos_left (by exact_mod_cast hj) hT
      have bd (ω) (hω : ω∈hit) := integral_distant mB (fun y hy => (inside y hy).trans (by linarith))
        finite (by positivity : 0<2*sqrt (T-sampleTime T n j)) hω
      let speed := 2*sqrt (T-sampleTime T n j)
      have sp : 0<speed := by dsimp [speed]; positivity
      have measurableKernel : Measurable (fun w : Ω×FiveSpace => fiveHeatDensity speed (grid j w.1) w.2) := by
        have mg : Measurable (grid j) := mx _
        unfold fiveHeatDensity; fun_prop
      have ok : IntegrableOn (fun ω => ∫ y in B, fiveHeatDensity speed (grid j ω) y) hit P :=
        (integrable_const C).mono' measurableKernel.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem mH] with ω hω
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => by unfold fiveHeatDensity; positivity)]
          exact bd _ hω)
      have b := setIntegral_mono_on ok (integrable_const C) mH bd
      simpa only [setIntegral_const,smul_eq_mul,mul_comm] using b)
    have endtime : sampleTime T n n = T := by unfold sampleTime; field_simp
    have eq : sampledEvent F T (3/4) n ∩ E = A n ∩ E := by
      ext ω
      constructor
      · intro ⟨h,e⟩
        exact ⟨fun i hi => by have lo := (h i hi.le).2; dsimp [F,grid] at *; linarith,e⟩
      · intro ⟨h,e⟩
        refine ⟨fun i hi => ?_,e⟩
        have bd : ‖grid i ω‖≤3/4 := by
          rcases Nat.lt_or_eq_of_le hi with lt|rfl
          · exact h i lt
          · simp only [grid,endtime]; exact (inside _ e).trans (by linarith)
        exact ⟨by dsimp [F]; linarith [norm_nonneg (grid i ω)],by change 3/4+‖grid i ω‖≤2*(3/4); linarith⟩
    rw [measureReal_restrict_apply' me,eq]
    nlinarith only [two,bud,mul_nonneg c₀ (measureReal_nonneg (μ:=P) (s:=A n))]
  have endeq : confinedEvent F T (3/4) = {ω | ∀ t ∈ Icc 0 T, ‖X ω t‖≤3/4} := by
    ext ω
    constructor
    · intro h t ht; have bd := (h t ht).2; dsimp [F] at bd; linarith
    · intro h t ht; exact ⟨by dsimp [F]; linarith [norm_nonneg (X ω t)],by dsimp [F]; linarith [h t ht]⟩
  rw [←endeq,←measureReal_restrict_apply' me]
  exact ge_of_tendsto lim approx

end UV.ClosedReturn

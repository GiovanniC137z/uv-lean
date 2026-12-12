import UV.ClosedFinishPair
/-! Distribution at arbitrary observation times via dyadic Markov
blocks. The estimate is uniform when the times stay separated. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal NNReal Topology
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

open private step step_integral push from UV.NeutralTipRadialGrid
open private block_law floor_block from UV.NeutralFinishWindow
open private UV.SeamAngular.node UV.SeamAngular.node_mem from UV.ContinueSeamClockLimit
private abbrev node := UV.SeamAngular.node
private local instance : IsProbabilityMeasure (quarticRadiusLaw neutralChargeDensity) := neutral_density_data.1

private theorem grid_span {h : ℝ} (hh : 0<h) (k : ℕ) (hk : 0<k) :
    (neutralGridLaw h k).map (fun p => (p k,p 0))=neutralGroundPairLaw (k*h) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using (neutral_grid_edge hh (n:=1) (i:=0) (by decide))
  | succ k hk ih =>
    have hp := mul_pos (Nat.cast_pos.mpr hk) hh
    rw [Nat.cast_succ,add_mul,one_mul]
    letI := neutral_ground_kernel_markov hh
    letI := neutral_ground_kernel_markov hp
    letI := neutral_ground_kernel_markov (add_pos hp hh)
    apply Measure.ext_of_lintegral
    intro f mf
    let g := fun q : ℝ × ℝ => ∫⁻ y,f (q.1,y) ∂neutralGroundKernel h q.2
    have mg : Measurable g := Measurable.lintegral_kernel_prod_right'
      (κ:=(neutralGroundKernel h).comap Prod.snd measurable_snd)
      (mf.comp ((measurable_fst.fst).prodMk measurable_snd))
    have m (i) : Measurable (fun p : NeutralGrid => (p i,p 0)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    rw [neutralGridLaw,lintegral_map mf (m _),
      Measure.lintegral_bind (f:=fun q : NeutralGrid => f (q (k+1),q 0))
        (step h).aemeasurable (mf.comp (m _)).aemeasurable]
    calc
      _ = ∫⁻ p, g p ∂(neutralGridLaw h k).map (fun p => (p k,p 0)) := by
        rw [lintegral_map mg (m _)]
        exact lintegral_congr fun p => step_integral hh p _ (mf.comp (m _))
      _ = _ := by
        rw [ih,neutralGroundPairLaw,neutralGroundPairLaw,Measure.lintegral_compProd mg,
          Measure.lintegral_compProd mf,←neutral_ground_kernel_compose hp hh]
        exact lintegral_congr fun r => (Kernel.lintegral_comp _ _ _ (mf.comp measurable_prodMk_left)).symm

private theorem block_span {T : ℝ} (hT : 0<T) {n i j : ℕ} (hij : i<j) (hj : j≤2^n) :
    (neutralContinuousRadialLaw hT).map (fun p => (p.val (node T n j),p.val (node T n i))) =
      neutralGroundPairLaw (node T n i - node T n j) := by
  have l : i+(j-i)=j := Nat.add_sub_of_le hij.le
  have q := block_law hT n i (j-i) (l.le.trans hj)
  have m : Measurable (fun p : RadialHistory T => fun k => p.val (node T n (i+min k (j-i)))) :=
    measurable_pi_lambda _ fun _ => ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have g := grid_span (show 0<T/2^n by positivity) _ (Nat.sub_pos_of_lt hij)
  rw [←q,Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) m] at g
  have eq : node T n i-node T n j=((j-i:ℕ):ℝ)*(T/2^n) := by
    unfold node UV.SeamAngular.node
    rw [Nat.cast_sub hij.le]
    ring
  rw [eq]
  simpa only [Function.comp_def,min_self,Nat.zero_min,add_zero,l] using g

private theorem node_approx {T : ℝ} (hT : 0<T) {s : ℝ} (hs : s∈Icc 0 T) :
    ∃ j : ℕ→ℕ, (∀ n,j n≤2^n) ∧ Tendsto (fun n => node T n (j n)) atTop (𝓝 s) := by
  rcases hs.2.eq_or_lt with rfl|p
  · exact ⟨fun _ => 0,fun _ => Nat.zero_le _, tendsto_const_nhds.congr fun n => by simp [node,UV.SeamAngular.node]⟩
  obtain ⟨j,hj,h⟩ := floor_block hT (sub_pos.mpr p) (sub_le_self _ hs.1)
  refine ⟨j,hj,?_⟩
  have l := h.const_sub T
  rw [sub_sub_cancel] at l
  exact l.congr fun _ => by unfold node UV.SeamAngular.node;ring

private theorem dominated_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Measure (ℝ×ℝ)) [IsFiniteMeasure ν] (f : Ω→ℝ×ℝ) (mf : Measurable f)
    (g : ℕ→Ω→ℝ×ℝ) (con : ∀ w,Tendsto (fun n => g n w) atTop (𝓝 (f w)))
    (mg : ∀ n,Measurable (g n)) (bd : ∀ᶠ n in atTop, μ.map (g n) ≤ ν) :
    μ.map f ≤ ν := by
  apply Measure.le_iff.mpr
  intro S _
  rw [S.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun h => le_iInf fun hu => (measure_mono h).trans ?_
  rw [Measure.map_apply mf hu.measurableSet]
  let s := fun n : ℕ => ⋂ m≥n,(g m) ⁻¹' U
  have mono : Monotone s := fun _ _ h => biInter_subset_biInter_left (Ici_subset_Ici.mpr h)
  have sub : f ⁻¹' U ⊆ ⋃ n,s n := by
    intro w hw
    obtain ⟨n,hn⟩ := eventually_atTop.1 ((con w).eventually (hu.mem_nhds hw))
    exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr fun m h => hn m h⟩
  refine (measure_mono sub).trans ?_
  rw [mono.measure_iUnion]
  apply iSup_le
  intro n
  obtain ⟨m,hm,b⟩ := ((eventually_ge_atTop n).and bd).exists
  exact (measure_mono (iInter₂_subset m hm)).trans
    ((Measure.map_apply (mg m) hu.measurableSet).symm.le.trans (b U))

/-- At any two distinct times, the exact prepared radial law is
dominated by a multiple of two flat quartic laws. The same constant
works for all ordered pairs separated by at least δ. -/
theorem neutral_radial_pair_domination {T δ : ℝ} (hT : 0<T) (hd : 0<δ) :
    ∃ C : ℝ≥0, ∀ s∈Icc 0 T, ∀ t∈Icc 0 T, δ≤t-s →
      (neutralContinuousRadialLaw hT).map (fun p => (p.val s,p.val t)) ≤
      C • (quarticRadiusLaw flatProfile).prod (quarticRadiusLaw flatProfile) := by
  obtain ⟨C,cmp⟩ := neutral_ground_pair_bound (half_pos hd) T
  refine ⟨C,?_⟩
  intro s hs t ht gap
  obtain ⟨j,hj,a⟩ := node_approx hT hs
  obtain ⟨i,hi,b⟩ := node_approx hT ht
  let read := fun x y => fun p : RadialHistory T => (p.val x,p.val y)
  have m (x y) : Measurable (read x y) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable.prodMk
      ((continuous_eval_const _).comp continuous_subtype_val).measurable
  apply dominated_limit _ _ _ (m s t) (fun n => read (node T n (j n)) (node T n (i n))) _
    (fun _ => m _ _)
  · filter_upwards [(b.sub a).eventually_const_lt ((half_lt_self hd).trans_le gap)] with n hn
    have lt : i n<j n := by
      by_contra! h
      have ge : node T n (i n)≤node T n (j n) := by
        unfold node UV.SeamAngular.node
        gcongr
      linarith
    rw [show (neutralContinuousRadialLaw hT).map (read _ _) = _ from block_span hT lt (hj n)]
    exact cmp _ ⟨hn.le,(sub_le_self _ (UV.SeamAngular.node_mem hT (hj n)).1).trans
      (UV.SeamAngular.node_mem hT (hi n)).2⟩
  exact fun p => ((p.val.continuous.tendsto _).comp a).prodMk_nhds ((p.val.continuous.tendsto _).comp b)

end UV.OpticalPairVolume

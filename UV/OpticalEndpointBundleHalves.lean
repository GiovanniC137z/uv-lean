import UV.OpticalEndpointBundleBisect
import UV.OpticalEndpointBundlePull

/-! Orthogonal splitting of the exact space-time Hilbert space, including arbitrary spatial measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]

abbrev halfRead (r:Bool) := pull _ (M.foldPoint_m r) (M.block_portion μ r)

theorem half_rep (r:Bool) (v:Lp ℂ 2 (M.spaceTime μ)) :
    ∀ᵐ x ∂M.half.spaceTime μ,M.halfRead μ r v x=v (M.foldPoint r x) :=
  pull_rep _ _ _ _

theorem block_integral {f:ℝ × X→ℂ} (m:Measurable f) (h:Integrable f (M.spaceTime μ)) :
    (∫ x,f x ∂M.spaceTime μ)=
    (∫ x,f (M.foldPoint false x) ∂M.half.spaceTime μ)+
    ∫ x,f (M.foldPoint true x) ∂M.half.spaceTime μ := by
  rw [←M.block_measure μ] at h
  rw [←M.block_measure μ,integral_add_measure (integrable_add_measure.mp h).1
    (integrable_add_measure.mp h).2,integral_map (M.foldPoint_m false).aemeasurable
    m.aestronglyMeasurable,integral_map (M.foldPoint_m true).aemeasurable m.aestronglyMeasurable]

theorem block_pair (v w:Lp ℂ 2 (M.spaceTime μ)) :
    ⟪v,w⟫=⟪M.halfRead μ false v,M.halfRead μ false w⟫+
      ⟪M.halfRead μ true v,M.halfRead μ true w⟫ := by
  have e (r:Bool) : (∫ x,⟪v (M.foldPoint r x),w (M.foldPoint r x)⟫ ∂M.half.spaceTime μ)=
      ⟪M.halfRead μ r v,M.halfRead μ r w⟫:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [M.half_rep μ r v,M.half_rep μ r w] with x a b
    rw [a,b]
  rw [L2.inner_def,M.block_integral μ (f:=fun x=>⟪v x,w x⟫) (continuous_inner.measurable.comp
    ((Lp.stronglyMeasurable v).measurable.prodMk (Lp.stronglyMeasurable w).measurable))
    (L2.integrable_inner (𝕜:=ℂ) v w),e,e]

theorem both_halves (v w:Lp ℂ 2 (M.half.spaceTime μ)) :
    ∃ x, M.halfRead μ false x=v ∧ M.halfRead μ true x=w := by
  let f (x:ℝ × X):=if x.1<M.half.T then v x else w (M.foldPoint true x)
  have m:Measurable f:=Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (Lp.stronglyMeasurable v).measurable ((Lp.stronglyMeasurable w).measurable.comp (M.foldPoint_m true))
  have l: (f ∘ M.foldPoint false)=ᵐ[M.half.spaceTime μ] v:=by
    filter_upwards [M.block_interior μ] with x hx
    exact if_pos hx.2
  have r: (f ∘ M.foldPoint true)=ᵐ[M.half.spaceTime μ] w:=by
    filter_upwards [M.block_interior μ] with x hx
    have t:¬ (M.foldPoint true x).1<M.half.T:=by
      change ¬ M.T-x.1<M.T/2
      have y:x.1<M.T/2:=hx.2
      linarith
    simp only [Function.comp_apply,f,if_neg t]
    change w (M.T-(M.T-x.1),x.2)=w x
    rw [sub_sub_cancel]
  have h:MemLp f 2 (M.spaceTime μ):=by
    rw [←M.block_measure μ,memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable,
      integrable_add_measure]
    constructor
    · rw [←memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable,
        memLp_map_measure_iff m.aestronglyMeasurable (M.foldPoint_m false).aemeasurable]
      exact (Lp.memLp v).ae_eq l.symm
    rw [←memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable,
      memLp_map_measure_iff m.aestronglyMeasurable (M.foldPoint_m true).aemeasurable]
    exact (Lp.memLp w).ae_eq r.symm
  refine ⟨h.toLp _,?_,?_⟩
  · apply Lp.ext
    filter_upwards [M.half_rep μ false (h.toLp _),M.block_ae μ false h.coeFn_toLp,l] with x a b c
    exact a.trans (b.trans c)
  apply Lp.ext
  filter_upwards [M.half_rep μ true (h.toLp _),M.block_ae μ true h.coeFn_toLp,r] with x a b c
  exact a.trans (b.trans c)

end Model

end UV.OpticalMoment

import UV.OpticalEndpointBundleFamily

/-! Measurable incoming and outgoing endpoint data. A delta in time always acts through its integral kernel against an actual spatial test. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel AllStrength Magnetic
variable {Z X:Type} [MeasurableSpace Z] [MeasurableSpace X]
   {K L:Z→Entry X} (μ:Measure X) [IsFiniteMeasure μ]
   {I:Type} [Countable I] [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
variable {J:Type} [Countable J] (d:HilbertBasis J ℂ (Lp ℂ 2 μ))

theorem start_sub (i:Bool) (t:ℝ) (u v:Lp ℂ 2 μ) :
    M.startSlot μ i t u - M.startSlot μ i t v=M.startSlot μ i t (u-v) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (M.startSlot μ i t u) (M.startSlot μ i t v),
    (M.raw_mem μ i t u).coeFn_toLp,(M.raw_mem μ i t v).coeFn_toLp,
    (M.raw_mem μ i t (u-v)).coeFn_toLp,Measure.quasiMeasurePreserving_snd.ae
      (Lp.coeFn_sub u v)] with x a c e f g
  rw [a,Pi.sub_apply]
  unfold startSlot
  rw [c,e,f,rawStart,rawStart,rawStart,g,Pi.sub_apply,mul_sub]

theorem start_c (i:Bool) (t:ℝ) : Continuous (M.startSlot μ i t) := by
  apply LipschitzWith.continuous (K:=⟨sqrt (M.slab.real univ),sqrt_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,M.start_sub,dist_eq_norm]
  exact M.start_bound μ i t (x-y)

include d in
theorem family_end (a:Family K) (i:Bool) (s:ℝ) (x:Lp ℂ 2 (M.spaceTime μ)) :
    StronglyMeasurable (fun z=>M.endRead (K z) μ i s x) := by
  apply from_coordinates d
  intro j
  let f:=fun q:Z × X=>∫ t,(M.fullEdge (K q.1) i).val (s,q.2) t*x t ∂M.spaceTime μ
  have mf:Measurable f:=(((M.family_edge a i).comp
    ((measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd)).prodMk
    measurable_snd)).mul ((Lp.stronglyMeasurable x).measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have h (z:Z):⟪d j,M.endRead (K z) μ i s x⟫=∫ t,f (z,t)*conj (d j t) ∂μ:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [((M.timeRead (K z) μ i x).atX s).rep μ] with t ht
    rw [RCLike.inner_apply]
    exact congrArg (fun u=>u*conj (d j t)) ht
  simp_rw [h]
  exact (mf.mul (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable (d j)).measurable.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

include d b
omit [DecidableEq I] in
theorem family_end_adj (a:Family K) (i:Bool) (s:ℝ) {v:Z→Lp ℂ 2 μ} (h:StronglyMeasurable v) :
    StronglyMeasurable (fun z=>(M.endRead (K z) μ i s).adjoint (v z)) := by
  apply from_coordinates b
  intro j
  simp_rw [ContinuousLinearMap.adjoint_inner_right]
  exact ((M.family_end μ d a i s (b j)).inner h).measurable

end Model

end UV.OpticalMoment

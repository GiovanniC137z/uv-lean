import UV.OpticalEndpointBundleNuclear
import UV.OpticalEndpointBundleKernel
import UV.OpticalEndpointBundleBoundary
import UV.OpticalEndpointArbitraryParameter

/-! Joint action of the actual forward and adjoint entries and their off-diagonal Schur determinant. No kernel bound uniform in the path parameter is required. -/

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

def Family (K:Z→Entry X) := Measurable (fun z:Z × ℝ × X × X=>
  (K z.1).hop z.2.1 z.2.2.1 z.2.2.2)

theorem Family.comp {Y:Type} [MeasurableSpace Y] (a:Family K) {g:Y→Z} (m:Measurable g) :
    Family (fun y=>K (g y)) :=
  Measurable.comp a ((m.comp measurable_fst).prodMk measurable_snd)

theorem Family.dagger (a:Family K) : Family (fun z=>(K z).dagger) :=
  Complex.continuous_conj.measurable.comp (Measurable.comp a (measurable_fst.prodMk
    (measurable_snd.fst.prodMk (measurable_snd.snd.snd.prodMk measurable_snd.snd.fst))))

omit [IsFiniteMeasure μ] in
theorem family_edge (a:Family K) (i:Bool) :
    Measurable (fun z:(Z × (ℝ × X)) × (ℝ × X)=>
      (M.fullEdge (K z.1.1) i).val z.1.2 z.2) :=
  (M.timeSlots.bareSlot_m i measurable_fst.snd.fst measurable_snd.fst).mul
    (Measurable.comp a (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd.snd))))

include b
omit [DecidableEq I] in
theorem family_op (a:Family K) (i:Bool) :
    Action (fun z=>M.fullOp (K z) μ i) :=
  kernel_act _ b _ (M.family_edge a i)

theorem family_det (a:Family K) :
    Measurable (fun z=>(M.offTerms (K z) μ b).det) :=
  partition_measurable (M.spaceTime μ) _ _ (M.family_edge a.dagger true)
    (M.family_edge a false) b

theorem family_res (a:Family K) :
    StronglyMeasurable (fun z=>(M.offTerms (K z) μ b).res) := by
  apply units_meas _ (fun z=>M.off_live (K z) μ b)
  simp_rw [M.off_op]
  exact stronglyMeasurable_const.sub (nuclear_meas b (M.family_op μ b a false)
    (M.family_op μ b a.dagger true) (fun _=>operator_square_columns _ _ b)
      (fun _=>operator_square_columns _ _ b))

theorem family_block (a:Family K) (i j:Bool) :
    Action (fun z=>M.invBlock (K z) μ b i j) := by
  have r:=Action.strong (M.family_res μ b a)
  have u:=M.family_op μ b a false
  have v:=M.family_op μ b a.dagger true
  have o:Action (fun _:Z=>(1:Lp ℂ 2 (M.spaceTime μ)→L[ℂ]Lp ℂ 2 (M.spaceTime μ))) :=
    fun _=>stronglyMeasurable_const
  cases i <;> cases j
  · exact r
  · exact (r.mul b u).minus
  · exact (v.mul b r).minus
  · exact o.plus ((v.mul b r).mul b u)

theorem family_dressed (a:Family K) (c:Family L) (i j k:Bool) :
    Action (fun z=>M.dressedSlot (K z) μ b i j k (L z)) :=
  (M.family_block μ b a i j).mul b (M.family_op μ b c k)

end Model

end UV.OpticalMoment

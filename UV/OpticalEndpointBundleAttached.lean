import UV.OpticalEndpointBundleProbes

/-! Measurability of the fixed-time terminal rows, their adjoints, and the no-interior-mark pairing. Smooth sections may vary jointly with the holonomy and all mode labels. -/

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

theorem Family.which (a:Family K) (i:Bool) : Family (fun z=>Model.which (K z) i) := by
  cases i
  · exact a
  · exact a.dagger

variable {v w:Z→Lp ℂ 2 μ} (mv:StronglyMeasurable v)
include b mv
theorem family_in (a:Family K) (i j:Bool) (t:ℝ) :
    StronglyMeasurable (fun z=>M.incomingLine (K z) μ b i j t (v z)) :=
  (M.family_block μ b a i j).act b ((M.start_c μ j t).comp_stronglyMeasurable mv)

include d
theorem family_out (a:Family K) (c:Family L) (i j:Bool) (t:ℝ) :
    StronglyMeasurable (fun z=>(M.terminalRow (K z) μ b i j t (L z)).adjoint (v z)) := by
  have u:=M.family_end_adj μ b d (a.which i) i t mv
  have f:=((M.family_dressed μ b a c (!i) j j).adj b).act b u
  by_cases h:i=j
  · simp only [terminalRow,if_pos h,map_sub,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]
    exact (M.family_end_adj μ b d c j t mv).sub f
  simp only [terminalRow,if_neg h,zero_sub,map_neg,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]
  exact f.neg

theorem family_pair (mw:StronglyMeasurable w) (a:Family K) (i j:Bool) (t s:ℝ) :
    Measurable (fun z=>⟪v z,M.boundaryPair (K z) μ b i j t s (w z)⟫) := by
  have u:=M.family_end_adj μ b d (a.which i) i t mv
  have q:StronglyMeasurable (fun z=>if i=j then M.directSlot j t s • w z else 0):=by
    by_cases h:i=j
    · simp only [if_pos h];exact stronglyMeasurable_const.smul mw
    simp only [if_neg h];exact stronglyMeasurable_const
  simp only [boundaryPair,inner_sub_right,←ContinuousLinearMap.adjoint_inner_left]
  exact ((mv.inner q).sub (u.inner (M.family_in μ b mw a (!i) j s))).measurable

end Model

end UV.OpticalMoment

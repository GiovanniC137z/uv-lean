import UV.OpticalEndpointBundleRetraction

/-! All eight causal cases at the cut. A leg crossing the interface factors into the two decaying endpoint weights, with a negative sign in the backward slot. -/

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



def partSlot (r l i:Bool) (t s:ℝ) :=
  if r=l then
    (if r then -M.half.directSlot (!i) t s else M.half.directSlot i t s)
  else if i=l then
    (if i then -M.half.exitWeight t else M.half.exitWeight t)*M.half.directSlot false M.half.T s
  else 0

theorem part_exact (r l i:Bool) {s t:ℝ} (a:t∈Ioo 0 M.half.T) (b:s∈Ioo 0 M.half.T) :
    M.directSlot i (M.foldTime r t) (M.foldTime l s)=M.partSlot r l i t s := by
  have h:t<M.T/2:=a.2
  have k:s<M.T/2:=b.2
  have f:M.T-s<t ↔ False:=iff_false_intro (by linarith)
  have d:M.T-t<s ↔ False:=iff_false_intro (by linarith)
  have z:s<M.T-t:=by linarith
  have w:t<M.T-s:=by linarith
  have g:M.T-t<M.T-s ↔ s<t:=by constructor <;> intro <;> linarith
  have j:M.T-s<M.T-t ↔ t<s:=by constructor <;> intro <;> linarith
  cases r <;> cases l <;> cases i <;>
    simp [partSlot,foldTime,directSlot,bareSlot_explicit,half,timeSlots,exitWeight,k,
      f,d,z,w,g,j,←Complex.exp_add] <;>
    (try split_ifs) <;> ring_nf

end Model

end UV.OpticalMoment

import UV.PhotonLimitOrder

/-! Continuous maps from future-supported vector tests to magnetic measurements before and after time reflection. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000
open Tempered Testing


def futureTests:Submodule ℝ Tests where
  carrier:={f | Future f}
  zero_mem':=fun _ _ _=>rfl
  add_mem':=by
    intro f g hf hg i x h
    change f i x+g i x=0
    rw [hf i x h,hg i x h,zero_add]
  smul_mem':=by
    intro a f hf i x h
    change a*f i x=0
    rw [hf i x h,mul_zero]

def curlMap:Tests→L[ℝ] Tests:=ContinuousLinearMap.pi fun i=>
  (d (i+1)).comp (ContinuousLinearMap.proj (i+2)) -
  (d (i+2)).comp (ContinuousLinearMap.proj (i+1))
def reverseMap:Tests→L[ℝ] Tests:=ContinuousLinearMap.pi fun i=>
  reflect.comp (ContinuousLinearMap.proj i)
def reflectedCurl:futureTests→L[ℝ] Tests:=curlMap.comp (reverseMap.comp futureTests.subtypeL)
def futureCurl:futureTests→L[ℝ] Tests:=curlMap.comp futureTests.subtypeL
theorem reflectedCurl_apply (f:futureTests):reflectedCurl f=curl (reverseTime f.val):=rfl
theorem futureCurl_apply (f:futureTests):futureCurl f=curl f.val:=rfl

end Family
end Cell
end UV.PhotonLimit

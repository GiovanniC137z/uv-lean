import UV.PhotonLimitSplitRay
import UV.PhotonLimitSplitOdd

/-! Joint periodic background on the physical position cell. The readout depth, both quadratures and the transverse projection of the three unit axes are unchanged. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable {R:ℝ} (hr:0<R) (a c:ℝ) (d:Panel) (z:Triple)

def scalarLine (R a c:ℝ) (d:Panel) (z:Triple) (r:Bool) (y:TwoBandPoint):ℝ:=
  unitMass R * ∑ i:d.1,scalarAt d z i (scalar r) c y.1 *
    part r (harmonic R i y.2*(gain R a i /freq R i:ℝ))

def vectorLine (l:Ray) (y:TwoBandPoint):Form:=
  unitMass R • ∑ i:d.1,(vectorAt d z i l (freq_pos hr i) c y.1 *
    part l.1 (harmonic R i y.2)) • beam R a i l.2

theorem scalar_ok (R:ℝ) (r:Bool):Continuous (scalarLine R a c d z r):=by
  unfold scalarLine
  have h (i):=scalar_continuous d z i (scalar r) c
  have b (i):=harmonic_cont R i
  fun_prop

theorem vector_ok (l:Ray):Continuous (vectorLine hr a c d z l):=by
  unfold vectorLine
  have h (i:d.1):=vector_continuous d z i l (freq_pos hr i) c
  have b (i):=harmonic_cont R i
  fun_prop

def scenery:Background R where
  field y:=∑ l,vectorLine hr a c d z l y
  scalarPart y:=∑ r,scalarLine R a c d z r y
  cf:=continuous_finset_sum _ fun l _=>vector_ok hr a c d z l
  cs:=continuous_finset_sum _ fun r _=>scalar_ok a c d z R r
  pf _ _ _:=by simp only [vectorLine,harmonic_shift hr]
  ps _ _ _:=by simp only [scalarLine,harmonic_shift hr]

end Join
end UV.PhotonLimit

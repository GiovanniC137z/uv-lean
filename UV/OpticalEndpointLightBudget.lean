import UV.OpticalEndpointLightEnvelope
import UV.OpticalEndpointLightTorus

/-! The transverse magnetic trace costs at most the fourth inverse depth moment. The estimate holds before averaging over the ground position, for every finite set and the full lattice sum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.RadialPhoton
variable {I:Type}

namespace Torus
variable (L:Torus I)
def C (e R:ℝ):ℝ:=832*e^2*exp (2*(R/4)*L.d)/L.d^3
theorem budget (e:ℝ) {r R:ℝ} (h:0<r) (b:r≤R):
    let f:=fun i=>gain r e (L.k i)^2
    Summable f ∧ ∑' i,f i≤L.C e R*(r⁻¹)^4:=by
  intro f
  have a:=L.gap
  have t:=L.doubled h
  have s:=t.1.mul_left (4*e^2/r^2)
  have m (i:I):f i≤(4*e^2/r^2)*(L.price r (L.slot i).1).toReal:=by
    rw [price,if_neg (L.live i),ENNReal.toReal_ofReal (by positivity)]
    exact compare_item e h (a.trans_le (ordered_torus_gap a (fun _=>le_rfl) (L.live i))) (L.lower i)
  have j:=s.of_nonneg_of_le (fun i=>sq_nonneg _) m
  refine ⟨j,(j.tsum_le_tsum m s).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left t.2 (by positivity : 0≤4*e^2/r^2)).trans
  have z:exp (2*(r/4)*L.d)≤exp (2*(R/4)*L.d):=by gcongr
  unfold C
  apply le_trans (b:=4*e^2/r^2*(26/L.d*(exp (2*(R/4)*L.d)/(2*(r/4)*L.d)^2)*2))
  · gcongr
  exact le_of_eq (by field_simp;ring)
end Torus


end UV.RadialLight

import UV.PhotonLimitSplitIdentify
import UV.PhotonLimitCutMatch

/-! Mixed fields have exactly the matching traces required by the determinant cut, including the sign of the scalar primitive. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable {R:ℝ} (hr:0<R) (a c:ℝ) (d:Panel) (z:Sample)

variable {s:ℝ} (p0:0<s)

include p0
theorem node_at {k:ℝ} (hk:0<k) (j:Option (Fin 3)) (b:Bool):
    node hk c (loc c b s) j=atom hk c j b s:=by
  have l:c-s≤c:=by linarith
  have e:c<c+s:=by linarith
  cases b
  · simp [node,sideOf,loc,not_lt.mpr l,show c-s-c= -s by ring,abs_of_pos p0]
  simp [node,sideOf,loc,e,abs_of_pos p0]

theorem at_half {k:ℝ} (hk:0<k) (j:Port) (b:Bool) (i:d.1) (x y:Sample):
    let w:=if b then y else x
    listen d (z,x,y) i j (node hk c (loc c b s) j.2)=
    listen d (z,w,w) i j (node hk 0 (-s) j.2):=by
  intro w
  have e: -s=loc 0 false s:=by simp [loc]
  rw [node_at c p0,e,node_at 0 p0,hear_atom,hear_atom]
  simp only [Bool.false_eq_true,if_false,w]

theorem match_half (x y:Sample) (b:Bool):
    let w:=if b then y else x
    Sew.Same (scenery hr a c d (z,x,y)) (scenery hr a 0 d (z,w,w)) c 0 (loc c b s) (-s):=by
  intro w
  constructor
  · intro v
    simp only [scenery,vectorLine,vectorAt]
    have e (l:Ray) (i:d.1):=at_half c d z p0 (freq_pos hr i) (ray l) b i x y
    simp only [ray] at e
    simp only [ray,e,w]
  intro v
  have h (c:ℝ) (t:Triple) (r:Bool) (u:ℝ):IntervalIntegrable
      (fun b=>scalarLine R a c d t r (b,v)) volume c u:=
    ((scalar_ok a c d t R r).comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..
  simp only [scenery]
  rw [intervalIntegral.integral_finset_sum (fun r _=>h _ _ r _),
    intervalIntegral.integral_finset_sum (fun r _=>h _ _ r _)]
  simp only [scalar_profile hr]
  have e (r:Bool) (i:d.1):=at_half c d z p0 (freq_pos hr i) (scalar r) b i x y
  simp only [scalar] at e
  simp only [scalar,e,w]

end Join
end UV.PhotonLimit

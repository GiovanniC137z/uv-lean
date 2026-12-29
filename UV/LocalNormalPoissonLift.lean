import UV.LocalNormalPoisson

/-! A local Poisson sample with a fourth-order spatial weight is a tame function of its normal measurements. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.RigidFinish
namespace Poisson

def lifted (z:S) (a:ℝ):ℝ:=(1+‖z‖)^4*poissonDensity a z

theorem diff (z:S) {a:ℝ} (p:0<a):
    HasDerivAt (lifted z) ((1+‖z‖)^4*((1-4*a^2/(a^2+‖z‖^2))/fac z a)) a:=
  (derivative z p).const_mul _

theorem cost (z:S) {a B:ℝ} (p:0<a) (b:a≤B):
    ‖lifted z a‖+‖deriv (lifted z) a‖≤(B+5)*(4/π^2)*(1+a⁻¹)^4:=by
  rw [(diff z p).deriv,lifted]
  change ‖(1+‖z‖)^4*(a/fac z a)‖+_≤_
  have h:=fac_pos z p
  rw [norm_mul,norm_mul,norm_div,norm_div,Real.norm_of_nonneg h.le,Real.norm_of_nonneg p.le,
    Real.norm_of_nonneg (by positivity:0≤(1+‖z‖)^4),←mul_add,←add_div]
  rw [mul_assoc (B+5)]
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (add_le_add b (scaled z p)) (compare z p) (by positivity) (by linarith))
  ring

theorem tame {ι α:Type} [Fintype ι] {u:Sample ι→ℝ} (h:Window u) (z:α→S):
    Tame (fun y x=>(lifted (z y) (u x):ℂ)):=by
  apply h.compose (fun y=>lifted (z y))
  · intro y;unfold lifted poissonDensity;fun_prop
  · exact fun _ _ a=>(diff _ a).differentiableAt
  exact fun B b=>⟨(B+5)*(4/π^2),4,by positivity,fun _ _ p q=>cost _ p q⟩

end Poisson
end UV.LocalNormal

import UV.LocalNormalClock

/-! Poisson kernel retaining its full width parameter and its derivative. The integrable fourth power of the spatial weight survives differentiation. -/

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

def fac (z:S) (a:ℝ):ℝ:=π^2*(a^2+‖z‖^2)^2

theorem fac_pos (z:S) {a:ℝ} (p:0<a):0<fac z a:=by unfold fac;positivity

theorem compare (z:S) {a:ℝ} (p:0<a):
    (1+‖z‖)^4/fac z a≤4/π^2*(1+a⁻¹)^4:=by
  have t:1+‖z‖^2≤(1+a⁻¹)^2*(a^2+‖z‖^2):=by
    have k:1≤(1+a⁻¹)^2*a^2:=by
      rw [←mul_pow,add_mul,inv_mul_cancel₀ p.ne',one_mul]
      nlinarith
    rw [mul_add]
    exact add_le_add k (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀
      (le_add_of_nonneg_right (by positivity))))
  have h:(1+‖z‖)^2≤2*((1+a⁻¹)^2*(a^2+‖z‖^2)):=by nlinarith [sq_nonneg (1-‖z‖)]
  rw [div_le_iff₀ (fac_pos _ p)]
  refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_)
  · ring_nf;exact le_rfl
  unfold fac
  field_simp
  ring

theorem derivative (z:S) {a:ℝ} (p:0<a):
    HasDerivAt (fun x=>poissonDensity x z) ((1-4*a^2/(a^2+‖z‖^2))/fac z a) a:=by
  have h:=hasDerivAt_id' a
  have b:=((((h.pow 2).add_const (‖z‖^2)).pow 2).const_mul (π^2))
  convert h.div b (fac_pos _ p).ne' using 1
  unfold fac
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem scaled (z:S) {a:ℝ} (p:0<a):‖1-4*a^2/(a^2+‖z‖^2)‖≤5:=by
  rw [Real.norm_eq_abs,abs_le]
  have h:4*a^2/(a^2+‖z‖^2)≤4:=by
    rw [div_le_iff₀ (by positivity)];nlinarith [sq_nonneg ‖z‖]
  constructor <;> linarith [show 0≤4*a^2/(a^2+‖z‖^2) by positivity]

end Poisson
end UV.LocalNormal

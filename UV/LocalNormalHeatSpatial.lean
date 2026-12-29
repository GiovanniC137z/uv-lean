import UV.LocalNormalHeatScale

/-! The same bounds for every displacement in space and every positive lapse, including equal time. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Jet
variable (j : Jet)

def H (N:ℕ):ℝ:=4^(N+1)*C*4*((N+2).factorial*exp 1)

theorem Hpos (N:ℕ):0≤H N:=by unfold H;have :=C_pos;positivity

theorem spatial (N:ℕ) (z:S) {t:ℝ} (h:0<t):
    (1+‖z‖)^N*(‖j.K z t‖+‖deriv (j.K z) t‖)≤H N*(1+t⁻¹)^4*(1+t)^(N+1):=by
  have a:=loc_pos z h
  have p:=C_pos
  refine (mul_le_mul_of_nonneg_left (j.scale z h) (by positivity)).trans ?_
  set u:=location z t
  have b:=(pow_le_pow_left₀ (by positivity) (size z h) (N+1))
  have d:=mul_le_mul_of_nonneg_right b (show 0≤C*(1+t⁻¹)^4*4*((1+u)*exp (-u)) by positivity)
  refine le_trans (le_of_eq ?_) (d.trans ?_)
  · rw [pow_succ];ring
  rw [mul_pow,mul_pow]
  unfold H
  convert mul_le_mul_of_nonneg_left (exp_pay a (N+1))
    (by positivity:0≤4^(N+1)*C*4*(1+t⁻¹)^4*(1+t)^(N+1)) using 1 <;> ring

end Jet
end UV.LocalNormal

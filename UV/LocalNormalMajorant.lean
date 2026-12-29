import UV.LocalNormalDispersion

/-! All fixed heat-shift moments share an integrable weight independent of the slab times, by spending part of the actual positive mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Clock
variable (c:Clock)
local notation "R" => (ℝ × ℝ)

theorem major {m:ℝ} (p:0<m) (N:ℕ):∃ W:R→ℝ,(∀ r,0≤W r) ∧ Integrable W c.measure ∧
    ∀ d r,rate m d r*(1+shift d r)^N≤W r:=by
  let a:=m^2-(m/2)^2
  have h:0<a:=by unfold a;nlinarith
  let b:=exp a*(a⁻¹^N*N.factorial)
  have t:0≤b:=by unfold b;positivity
  refine ⟨_,fun r=>mul_nonneg t (show 0≤rate (m/2) 0 r from (exp_pos _).le),
    (c.lap (half_pos p) 0).1.const_mul _,fun d r=>?_⟩
  have e:=pos d r
  have l:rate (m/2) d r≤rate (m/2) 0 r:=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mono d r) (neg_nonpos.mpr (sq_nonneg _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l t)
  have k:=gamma_exp (by positivity:0≤a*(1+shift d r)) N
  have y:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k (by positivity:0≤a⁻¹^N)) (exp_pos a).le)
    (show 0≤rate (m/2) d r from (exp_pos _).le)
  refine le_trans (le_of_eq ?_) y
  rw [←mul_assoc (a⁻¹^N),←mul_pow,inv_mul_cancel_left₀ h.ne']
  unfold rate
  rw [mul_left_comm (exp a) ((1+shift d r)^N),mul_assoc,←exp_add,←exp_add,mul_comm]
  congr 2
  unfold a
  ring

end Clock
end UV.LocalNormal

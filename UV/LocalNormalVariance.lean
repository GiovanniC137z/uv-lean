import UV.LocalNormalHS

/-! Free equal-time variance of the Poisson-smoothed massive scalar with both endpoints and the spatial Fourier factor (2π)⁻³. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace EqualTime
variable {m a:ℝ}

def density (m a:ℝ) (k:S):ℝ:=exp (-2*a*‖k‖)/(2*√(m^2+‖k‖^2))
def var (m a:ℝ):ℝ:=(2*π)⁻¹^3*∫ k,density m a k
def maj (m:ℝ):ℝ:=(2*π)⁻¹^3*∫ k:S,exp (-‖k‖)/(2*m)

theorem var_m (m:ℝ):Measurable (var m):=by
  have e:Measurable (fun z:ℝ × S=>density m z.1 z.2):=by unfold density;fun_prop
  exact measurable_const.mul e.stronglyMeasurable.integral_prod_right'.measurable

theorem pos (m a:ℝ):0≤var m a:=by
  unfold var
  apply mul_nonneg (by positivity)
  exact integral_nonneg fun _=>by unfold density;positivity

theorem maj_i (m:ℝ):Integrable (fun k:S=>exp (-‖k‖)/(2*m)):=by
  apply Integrable.div_const
  have w:Integrable (fun z:S=>weight 4 ‖z‖):=
    w_integrable (by norm_num [Spatial,finrank_euclideanSpace])
  refine (w.const_mul ((4:ℕ).factorial*exp 1)).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (exp_pos _).le,weight,←div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_comm,show (4:ℕ)=3+1 by rfl,pow_succ,mul_assoc]
  exact exp_pay (norm_nonneg z) 3

theorem point (h:0<m) (p:0<a) (k:S):
    density m a (a⁻¹ • k)≤exp (-‖k‖)/(2*m):=by
  rw [density,norm_smul,Real.norm_of_nonneg (by positivity:0≤a⁻¹),mul_assoc,
    mul_inv_cancel_left₀ p.ne']
  gcongr
  · linarith [norm_nonneg k]
  exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a⁻¹*‖k‖)])

end EqualTime
end UV.LocalNormal

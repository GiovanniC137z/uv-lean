import UV.LocalNormalRegion

/-! Equal-time one-particle normal packets. Their covariance is the massive smeared function of the same normal field used in the Wick graphs. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {W:Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

structure Frame (F:NormalField) (W:Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  ξ:S→W
  cont:Continuous ξ
  pairing:∀ x y,⟪ξ x,ξ y⟫=(massive F.M F.h 0 (x-y):ℂ)

def cost (F:NormalField):ℝ:=∫ z,|massive F.M F.h 0 z|
theorem cost_pos (F:NormalField):0≤cost F:=integral_nonneg fun _=>abs_nonneg _

theorem cov_i (F:NormalField):Integrable (fun x=>|massive F.M F.h 0 x|):=by
  obtain ⟨C,p,e⟩:=F.rapid 4
  have w:Integrable (fun z:S=>weight 4 ‖z‖):=
    w_integrable (by norm_num [Spatial,finrank_euclideanSpace])
  refine (w.const_mul C).mono'
    (massive_measurable F measurable_const measurable_id).abs.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_abs,weight,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact e 0 z

namespace Frame
variable {F:NormalField} (A:Frame F W) (D:Region)

def corr (x y:S):ℝ:=‖⟪A.ξ x,A.ξ y⟫‖

theorem matrix (x y:S):A.corr x y=|massive F.M F.h 0 (x-y)|:=by
  rw [corr,A.pairing,Complex.norm_real,Real.norm_eq_abs]

theorem unit (x:S):‖A.ξ x‖=1:=by
  rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow,norm_sq_eq_re_inner (𝕜:=ℂ),
    A.pairing,sub_self,F.variance];simp

theorem nn (x y:S):0≤A.corr x y:=norm_nonneg _
theorem symm (x y:S):A.corr x y=A.corr y x:=norm_inner_symm ..
theorem le (x y:S):A.corr x y≤1:=(norm_inner_le_norm ..).trans_eq (by rw [A.unit,A.unit,one_mul])

theorem bound (x:S):(∫ y,A.corr x y ∂D.μ)≤cost F:=by
  simp_rw [matrix]
  exact (D.integral_bound (fun _=>abs_nonneg _) ((cov_i F).comp_sub_left x)).trans_eq
    (integral_sub_left_eq_self (fun z=>|massive F.M F.h 0 z|) volume x)

end Frame
end UV.LocalNormal

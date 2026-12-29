import UV.LocalNormalFrame

/-! Synthesis of a continuous family of packet coefficients and its nonnegative spatial quadratic majorant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {W:Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace Frame
variable {F:NormalField} (A:Frame F W) (D:Region)
variable (v:W)

def f (x:S):ℂ:=⟪A.ξ x,v⟫
def U (x:S):W:=A.f v x • A.ξ x
def row (p:S × S):ℝ:=‖A.f v p.1‖^2*A.corr p.1 p.2
def costSlot:ℝ:=∫ x,‖A.f v x‖^2 ∂D.μ

theorem f_cont:Continuous (A.f v):=A.cont.inner continuous_const
theorem f_le (x:S):‖A.f v x‖≤‖v‖:=by
  refine (norm_inner_le_norm ..).trans_eq ?_
  rw [A.unit,one_mul]

theorem f_i:Integrable (fun x=>‖A.f v x‖^2) D.μ:=by
  refine (integrable_const (‖v‖^2)).mono'
    ((A.f_cont v).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.f_le _ _) _

theorem U_i:Integrable (A.U v) D.μ:=by
  refine (integrable_const ‖v‖).mono' ((A.f_cont v).smul A.cont).aestronglyMeasurable ?_
  filter_upwards with x
  rw [U,norm_smul,A.unit,mul_one];exact A.f_le _ _

theorem row_nn (p:S × S):0≤A.row v p:=mul_nonneg (sq_nonneg _) (A.nn _ _)

theorem row_i:Integrable (A.row v) (D.μ.prod D.μ):=by
  refine (integrable_const (‖v‖^2)).mono' ?_ ?_
  · have a:=A.cont
    unfold row f corr;fun_prop
  filter_upwards with p
  rw [Real.norm_of_nonneg (A.row_nn _ _),row]
  exact (mul_le_of_le_one_right (sq_nonneg _) (A.le ..)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (A.f_le ..) _)

theorem row_le:(∫ p,A.row v p ∂D.μ.prod D.μ)≤A.costSlot D v*cost F:=by
  rw [integral_prod _ (A.row_i D v),costSlot,←integral_mul_const]
  refine integral_mono (A.row_i D v).integral_prod_left ((A.f_i D v).mul_const _) ?_
  intro x
  simp only [row,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (A.bound D x) (sq_nonneg _)

end Frame
end UV.LocalNormal

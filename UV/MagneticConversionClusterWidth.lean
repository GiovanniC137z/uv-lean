import UV.MagneticConversionClusterDecay

/-! Local width law and logarithmic derivative. The same normal sample is used on both sides of a vertex. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

structure Depth where
  L:ℝ
  length:0<L
  δ:ℝ
  power:0<δ

namespace Depth
variable (P:Depth)
def w (x:ℝ):ℝ:=P.L*(1+x^2)^(-(P.δ/3))
def slope (x:ℝ):ℝ:=-(P.δ/3)*(2*x/(1+x^2))

theorem w_pos (x:ℝ):0<P.w x:=by
  unfold w;have :=P.length;positivity

theorem w_le (x:ℝ):P.w x≤P.L:=
  mul_le_of_le_one_right P.length.le (rpow_le_one_of_one_le_of_nonpos (by nlinarith)
    (by linarith [P.power]))

theorem slope_bound (x:ℝ):‖P.slope x‖≤P.δ/3:=by
  have u:=P.power
  rw [slope,norm_mul,norm_neg,Real.norm_of_nonneg (by positivity : 0≤P.δ/3)]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x+1)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x-1)]

theorem w_deriv (x:ℝ):HasDerivAt P.w (P.slope x*P.w x) x:=by
  have h:HasDerivAt (fun x:ℝ=>1+x^2) (2*x) x:=by
    simpa using ((hasDerivAt_id' x).pow 2).const_add (1:ℝ)
  unfold w slope
  convert (h.rpow_const (p:=-(P.δ/3)) (Or.inl (by positivity))).const_mul P.L using 1
  rw [rpow_sub_one (by positivity)]
  ring

theorem inverse_polynomial:∃ C:ℝ,∃ k:ℕ,0≤C ∧ ∀ r:ℝ,0≤r→∀ x:ℝ,‖x‖≤r→
    1+(P.w x)⁻¹≤C*(1+r)^k:=by
  have p:=P.length
  obtain ⟨k,h⟩:=exists_nat_gt (P.δ/3)
  refine ⟨1+P.L⁻¹,2*k,by positivity,fun r a x e=>?_⟩
  rw [w,Real.rpow_neg (by positivity),mul_inv,inv_inv,add_mul,one_mul]
  apply add_le_add (one_le_pow₀ (by linarith))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (rpow_le_rpow_of_exponent_le (by nlinarith) h.le).trans ?_
  rw [rpow_natCast,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have v:=pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [Real.norm_eq_abs,sq_abs] at v
  nlinarith

def attenuation (d:ℕ) (t x:ℝ):ℝ:=exp (-((P.w x*t)^d))

theorem attenuation_derivative {d:ℕ} (g:0<d) (t x:ℝ):
    HasDerivAt (P.attenuation d t)
      (P.attenuation d t x * (-(d:ℝ)*P.slope x*(P.w x*t)^d)) x:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero g.ne'
  convert ((((P.w_deriv x).mul_const t).pow (m+1)).neg.exp) using 1
  unfold attenuation
  rw [Pi.neg_apply,Pi.pow_apply,Nat.succ_eq_add_one,Nat.add_sub_cancel,pow_succ]
  ring
end Depth


end Cluster
end UV.Conversion

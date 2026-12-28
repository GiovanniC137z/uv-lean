import UV.ParityAnalyticPairs
import UV.ContinueFiveBallPortalHeat

/-! The signed momenta are k and k+Q on the selected Euclidean
sector plane. The return and outward vertices have opposite spin
commutators. Their product has no residual spin-orbit cross term. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator RealInnerProductSpace
open UV.SectorPlane

variable (Q k : ScalarMomentum) (u : UnitVector ScalarMomentum)
  (hQ : ⟪u.val,Q⟫=0)

theorem unit_square : diracSlash u.val*diracSlash u.val=1 := by
  simpa only [u.property,one_pow,Complex.ofReal_one,one_smul] using diracSlash_sq u.val

def elementary (k l : ScalarMomentum) (u : UnitVector ScalarMomentum) :=
  diracSlash k*diracSlash u.val+diracSlash u.val*diracSlash l

theorem return_vertex :
    elementary k (k+Q) u=
      ((2*⟪u.val,k⟫:ℝ):ℂ) • (1:DiracMatrix)+diracSlash u.val*diracSlash Q := by
  rw [elementary,diracSlash_add,mul_add,←add_assoc,add_comm (diracSlash k*diracSlash u.val),
    wilson_slash_anticommutator]

include hQ in
theorem out_vertex :
    elementary (k+Q) k u=
      ((2*⟪u.val,k⟫:ℝ):ℂ) • (1:DiracMatrix)-diracSlash u.val*diracSlash Q := by
  have he := wilson_slash_anticommutator u.val Q
  rw [hQ,mul_zero,Complex.ofReal_zero,zero_smul] at he
  rw [elementary,diracSlash_add,add_mul,eq_neg_of_add_eq_zero_right he,
    ←wilson_slash_anticommutator]
  abel

include hQ in
theorem spin_product :
    elementary k (k+Q) u*elementary (k+Q) k u=
      (((2*⟪u.val,k⟫)^2+‖Q‖^2:ℝ):ℂ) • (1:DiracMatrix) := by
  have he := wilson_slash_anticommutator u.val Q
  rw [hQ,mul_zero,Complex.ofReal_zero,zero_smul] at he
  have hs : (diracSlash u.val*diracSlash Q)*(diracSlash u.val*diracSlash Q)=
      -((‖Q‖^2:ℝ):ℂ) • (1:DiracMatrix) := by
    rw [←mul_assoc,mul_assoc (diracSlash u.val) (diracSlash Q) (diracSlash u.val),
      eq_neg_of_add_eq_zero_right he,mul_neg,←mul_assoc,unit_square,one_mul,neg_mul,diracSlash_sq,
      neg_smul]
  rw [return_vertex,out_vertex Q k u hQ,add_mul,mul_sub,mul_sub,hs,smul_mul_smul,
    one_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  simp only [Complex.ofReal_add,Complex.ofReal_pow,←pow_two,add_smul,neg_smul]
  abel

include hQ in
theorem spin_scalar :
    scalarTrace (elementary k (k+Q) u*elementary (k+Q) k u)=
      4*((2*⟪u.val,k⟫)^2+‖Q‖^2) := by
  rw [spin_product Q k u hQ]
  change (Matrix.trace ((((2*⟪u.val,k⟫)^2+‖Q‖^2:ℝ):ℂ) • (1:DiracMatrix))).re=_
  rw [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.natCast_re,mul_comm]
  norm_num

end UV.ParityFinish

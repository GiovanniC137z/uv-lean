import UV.RelativeChordDeterminantLimit
import UV.WilsonChargeVacuum
import UV.CliffordLateTraceIdentities

/-! Accretivity and a chiral involution for a finite spin compression.
The positive determinant argument is independent of its dimension. -/
noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real Matrix UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator

open private form form_skew from UV.WilsonChargeAccretive

namespace Chiral
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

def shift (m : ℝ) (T : Mat) := (m:ℂ) • (1:Mat) + T

theorem gap {m : ℝ} (hm : 0<m) {T : Mat} (ht : Tᴴ = -T) :
    IsUnit (shift m T) ∧ ‖(shift m T)⁻¹‖ ≤ m⁻¹ := by
  have h (x : I → ℂ) : m*(∑ i,‖x i‖^2) ≤ (star x ⬝ᵥ (shift m T) *ᵥ x).re := by
    simp only [shift,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
    have sk : (star x ⬝ᵥ T *ᵥ x).re = 0 := form_skew T ht x
    rw [sk,add_zero]
    have sq : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖^2 := by
      simp only [dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
        Complex.sq_norm,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply,neg_mul,sub_neg_eq_add]
    rw [sq]
  obtain ⟨u,hb⟩ := inverse_from_gap hm _ h
  refine ⟨u,?_⟩
  rw [cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le)
  intro y
  simpa only [div_eq_mul_inv,mul_comm m⁻¹] using hb (WithLp.ofLp y)

theorem positive {m : ℝ} (hm : 0<m) {T G : Mat} (ht : Tᴴ = -T)
    (hg : G*G=1) (odd : G*T*G= -T) :
    0 < (shift m T).det.re ∧ (shift m T).det.im=0 := by
  let D := fun t : ℝ => shift m ((t:ℂ) • T)
  have sk (t : ℝ) : ((t:ℂ) • T)ᴴ = -((t:ℂ) • T) := by
    simp [ht]
  have real (t : ℝ) : (D t).det.im=0 := by
    have p : G*D t*G = (D t)ᴴ := by
      simp only [D,shift,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,hg,odd,
        conjTranspose_add,sk,conjTranspose_smul,conjTranspose_one,Complex.star_def,
        Complex.conj_ofReal,smul_neg]
    have eq := congrArg Matrix.det p
    have h := congrArg Matrix.det hg
    rw [det_mul,det_one] at h
    rw [det_mul,det_mul,mul_right_comm,h,one_mul,det_conjTranspose] at eq
    have im := congrArg Complex.im eq
    simp only [Complex.star_def,Complex.conj_im] at im
    linarith
  suffices 0 < (D 1).det.re ∧ (D 1).det.im=0 by simpa [D] using this
  refine ⟨?_,real 1⟩
  have init : 0 < (D 0).det.re := by
    simp only [D,shift,Complex.ofReal_zero,zero_smul,add_zero,det_smul,det_one,mul_one,
      ←Complex.ofReal_pow,Complex.ofReal_re]
    positivity
  have hc : Continuous (fun t => (D t).det.re) := by unfold D shift; fun_prop
  by_contra! bad
  obtain ⟨t,_,ht'⟩ := intermediate_value_Icc' (f:=fun t => (D t).det.re) zero_le_one hc.continuousOn
    (show 0 ∈ Set.Icc (D 1).det.re (D 0).det.re from ⟨bad,init.le⟩)
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (gap hm (sk t)).1))
    (Complex.ext ht' (real t))


theorem opnorm (T : Mat) : ‖T‖ ≤ √(squareSum T) := by
  rw [cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  have h : 0 ≤ squareSum T := by unfold squareSum; positivity
  rw [mul_pow,sq_sqrt h,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  unfold squareSum
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change ‖∑ j,T i j * x j‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Chiral
end UV.RelativeSoft

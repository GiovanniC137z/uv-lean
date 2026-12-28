import UV.PairDiracSpectral

/-! Gap and tail estimates independent of the dimension of the
Hermitian section. The second bound is only needed locally in the
background, for differentiation under a bounded open symbol. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {B : Mat J} (h : IsHermitian B)

omit [Nonempty J] in
theorem diag_le {f : J → ℂ} (hf : ∀ j,‖f j‖≤1) :
    ‖diagonal f‖≤1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖(diagonal f *ᵥ (v : J → ℂ)) i‖^2≤‖v i‖^2
  rw [Matrix.mulVec_diagonal,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf i)) _

theorem rotation_norm : ‖(rotation h).val‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq,← CStarRing.norm_star_mul_self,one_pow]
  change ‖((rotation h)⁻¹).val * (rotation h).val‖=1
  rw [Units.inv_mul,norm_one]

theorem diag_bound {f : J → ℂ} (hf : ∀ j,‖f j‖≤1) :
    ‖diagMap h f‖≤1 := by
  have hi : ‖((rotation h)⁻¹).val‖=1 := by
    change ‖star (rotation h).val‖=1
    rw [norm_star,rotation_norm]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [hi,rotation_norm,one_mul,mul_one]
  exact diag_le hf

include h
theorem block_bound (z : Line) : ‖blockR z B‖≤1 := by
  rw [block_diag h]
  apply diag_bound
  intro i
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (rim_far _ _ _)

theorem block_tail (z : Line) : ‖blockR z B‖≤(1+‖B‖)*ray z.1 := by
  have he : param z • blockR z B=1+B*blockR z B := by
    have hh := block_id h z
    rw [blockGap,sub_mul,smul_mul_assoc,one_mul] at hh
    exact sub_eq_iff_eq_add.mp hh
  have hb : ‖param z‖*‖blockR z B‖≤1+‖B‖ := by
    rw [← norm_smul,he]
    apply (norm_add_le _ _).trans
    rw [norm_one]
    exact add_le_add le_rfl ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (block_bound h z)))
  have hr : ray z.1=‖param z‖⁻¹ := by
    simpa [param] using (rim_abs z.1 0 z.2).symm
  have hp : 0<‖param z‖ := by
    have h' := rim_far z.1 z.2 0
    simpa [param] using zero_lt_one.trans_le h'
  rw [hr,←div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
  exact hb

end UV.PairPlane.Diagonal

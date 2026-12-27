import UV.ZeroHeatNuclear
import UV.WilsonChargeHSOperator

/-! A square-summable row family on the physical Hilbert space. Both
row and column square sums are finite in the same orthonormal basis. -/

noncomputable section
open UV.SectorPlane
open scoped ComplexInnerProductSpace
namespace UV.CellSpectrum

open private norm_sq_tsum from UV.WilsonChargeHSOperator

variable {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : HilbertBasis I ℂ H) (v : I → H) (h : Summable fun i => ‖v i‖^2)

include h in
theorem image_square (x : H) : Summable (fun i => ‖⟪v i,x⟫‖^2) :=
  (h.mul_right (‖x‖^2)).of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _)

def rowImage : H →L[ℂ] ℓ²(I,ℂ) :=
  let T : H →ₗ[ℂ] ℓ²(I,ℂ) := {
    toFun := fun x => ⟨fun i => ⟪v i,x⟫, memℓp_gen (by simpa using image_square v h x)⟩
    map_add' := fun x y => by ext i; exact inner_add_right ..
    map_smul' := fun c x => by ext i; exact inner_smul_right .. }
  T.mkContinuous (Real.sqrt (∑' i,‖v i‖^2)) fun x => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),← norm_sq_tsum,← tsum_mul_right]
    apply (image_square v h x).tsum_le_tsum _ (h.mul_right _)
    intro i
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

def rows : H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (rowImage v h)

theorem read_rows (x : H) (i : I) : ⟪b i,rows b v h x⟫ = ⟪v i,x⟫ := by
  change ⟪b i,b.repr.symm (rowImage v h x)⟫ = _
  rw [← b.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

variable [CompleteSpace H]

theorem rows_adjoint (i : I) : (rows b v h).adjoint (b i) = v i := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,read_rows]

theorem rows_square : Summable (fun i => ‖rows b v h (b i)‖^2) := by
  have hA : Summable (fun i => ‖(rows b v h).adjoint (b i)‖^2) := by
    simp_rw [rows_adjoint]
    exact h
  simpa using SlabKernel.square_adjoint_columns b _ hA

end UV.CellSpectrum
import UV.WilsonChargeDetLimit
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The bounded operator on the full Fourier-spin Hilbert space from its
jointly square-summable matrix. Both slot indices are retained. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Filter
open scoped ComplexConjugate ComplexInnerProductSpace Topology
variable {I : Type*} (A : I→I→ℂ) (hs : Summable (fun q : I×I => ‖A q.1 q.2‖^2))

def modeBasis (I : Type*) : HilbertBasis I ℂ (ℓ²(I,ℂ)) := ⟨LinearIsometryEquiv.refl ℂ _⟩

private theorem norm_sq_tsum (x : ℓ²(I,ℂ)) : (∑' i, ‖x i‖^2)=‖x‖^2 := by
  simpa using (lp.hasSum_norm (p:=2) (by norm_num) x).tsum_eq

private def rowVector (i : I) : ℓ²(I,ℂ) :=
  ⟨fun j => conj (A i j),memℓp_gen (by simpa using hs.prod_factor i)⟩

private theorem row_square (i : I) : ‖rowVector A hs i‖^2=∑' j, ‖A i j‖^2 := by
  rw [←norm_sq_tsum]
  simp [rowVector]

private theorem row_square_sum : Summable (fun i => ‖rowVector A hs i‖^2) := by
  simp_rw [row_square]
  exact hs.prod

private theorem output_square (x : ℓ²(I,ℂ)) :
    Summable (fun i => ‖⟪rowVector A hs i,x⟫‖^2) :=
  ((row_square_sum A hs).mul_right (‖x‖^2)).of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
    rw [←mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _)

/-- Matrix action on every square-summable Fourier vector. -/
def fullMatrixOperator : ℓ²(I,ℂ) →L[ℂ] ℓ²(I,ℂ) :=
  let T : ℓ²(I,ℂ) →ₗ[ℂ] ℓ²(I,ℂ) := {
    toFun := fun x => ⟨fun i => ⟪rowVector A hs i,x⟫, memℓp_gen (by simpa using output_square A hs x)⟩
    map_add' := fun x y => by ext i; exact inner_add_right ..
    map_smul' := fun c x => by ext i; exact inner_smul_right .. }
  T.mkContinuous (Real.sqrt (∑' i,‖rowVector A hs i‖^2)) fun x => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),←norm_sq_tsum,←tsum_mul_right]
    apply (output_square A hs x).tsum_le_tsum _ ((row_square_sum A hs).mul_right _)
    intro i
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem full_matrix_op_norm : ‖fullMatrixOperator A hs‖ ≤ Real.sqrt (∑' q : I×I, ‖A q.1 q.2‖^2) := by
  unfold fullMatrixOperator
  apply (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _).trans_eq
  congr 1
  simp_rw [row_square]
  exact hs.tsum_prod.symm

theorem full_matrix_entry (i j : I) :
    ⟪modeBasis I i, fullMatrixOperator A hs (modeBasis I j)⟫ = A i j := by
  classical
  rw [←(modeBasis I).repr_apply_apply]
  change ⟪rowVector A hs i,lp.single 2 j (1:ℂ)⟫=_
  rw [lp.inner_single_right]
  simp [rowVector,RCLike.inner_apply]

theorem full_matrix_hilbert_schmidt : Summable (fun i => ‖fullMatrixOperator A hs (modeBasis I i)‖^2) := by
  have h (i j : I) : fullMatrixOperator A hs (modeBasis I i) j = A j i := by
    have eq := full_matrix_entry A hs j i
    rwa [←(modeBasis I).repr_apply_apply] at eq
  simp_rw [←norm_sq_tsum,h]
  exact hs.prod_symm.prod

end UV.WilsonCharge

import UV.CliffordWard
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Finite regulator calculations for the lifted source, Schur readout
and gauge-fixed Euclidean photon. Indices are intrinsic to one fixed sector plane. -/
noncomputable section
namespace UV.SectorPlane
open Matrix
open scoped ComplexOrder
variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem covariant_lift_ratio (D T D₀ T₀ : Matrix I I ℂ) :
    (T*D*T).det/(T₀*D₀*T₀).det = D.det/D₀.det * (T.det/T₀.det)^2 := by
  simp only [det_mul,div_eq_mul_inv,mul_inv]
  ring

set_option maxHeartbeats 600000 in
theorem schur_covariances (B : Matrix I I ℂ) (D : Matrix J J ℂ) (E : Matrix J I ℂ)
    (F : Matrix K I ℂ) (O : Matrix K J ℂ)
    (hd : D.PosDef) (hp : (fromBlocks B Eᴴ E D).PosDef) :
    let S := B - Eᴴ * D⁻¹ * E
    let Q := F - O * D⁻¹ * E
    let U := fromBlocks (1 : Matrix I I ℂ) (0 : Matrix I J ℂ) F O
    U * (fromBlocks B Eᴴ E D)⁻¹ * Uᴴ =
      fromBlocks S⁻¹ (S⁻¹*Qᴴ) (Q*S⁻¹) (Q*S⁻¹*Qᴴ + O*D⁻¹*Oᴴ) := by
  intro S Q U
  letI := hd.isUnit.invertible
  letI := hp.isUnit.invertible
  letI := invertibleOfFromBlocks₂₂Invertible B Eᴴ E D
  have inv := invOf_fromBlocks₂₂_eq B Eᴴ E D
  simp only [invOf_eq_nonsing_inv] at inv
  have d : (D⁻¹)ᴴ = D⁻¹ := by rw [conjTranspose_nonsing_inv,hd.isHermitian.eq]
  rw [inv]
  unfold Q U
  rw [fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [conjTranspose_zero,conjTranspose_one, Matrix.zero_mul,Matrix.mul_zero,
    add_zero,Matrix.one_mul,Matrix.mul_one,conjTranspose_sub,conjTranspose_mul,d]
  unfold S
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_assoc]
  congr 1
  abel

theorem photon_inverse (T L : Matrix I I ℂ) (ht : T*T=T) (hl : L*L=L)
    (htl : T*L=0) (hlt : L*T=0) (h : T+L=1) (x z F : ℝ)
    (hx : x ≠ 0) (hz : z ≠ 0) (hf : F ≠ 0) :
    ((x*F⁻¹) • (T+z⁻¹ • L))⁻¹ = (F/x) • (T+z • L) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,
    show x*F⁻¹*(F/x)=1 by field_simp,one_smul]
  simp only [Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,ht,hl,htl,hlt,
    smul_zero,add_zero,zero_add,smul_smul,mul_inv_cancel₀ hz,one_smul,h]

end UV.SectorPlane

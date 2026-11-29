import UV.ContinueTwoBandResolvent
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Arbitrary finite charged slots on the fixed sector plane. The grading is
a Hermitian involution and the spatial hop is Hermitian and odd. All symbols
and inverses below are ordinary finite complex matrices; `ξ` is the real
Euclidean carrier frequency. -/

noncomputable section
open Matrix Complex
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "slotOp" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

structure GradedHopping (ι : Type*) [Fintype ι] [DecidableEq ι] where
  beta : Matrix ι ι ℂ
  hop : Matrix ι ι ℂ
  betaHermitian : beta.IsHermitian
  hopHermitian : hop.IsHermitian
  involution : beta*beta=1
  odd : beta*hop = -(hop*beta)

def GradedHopping.hamiltonian (A : GradedHopping ι) (m : ℝ) := (m:ℂ) • A.beta + A.hop

def GradedHopping.symbol (A : GradedHopping ι) (m ξ : ℝ) :=
  (I*ξ) • (1 : Matrix ι ι ℂ) + A.hamiltonian m

def GradedHopping.resolvent (A : GradedHopping ι) (m ξ : ℝ) := (A.symbol m ξ)⁻¹

theorem GradedHopping.hamiltonian_hermitian (A : GradedHopping ι) (m : ℝ) :
    (A.hamiltonian m).IsHermitian := by
  change ((m:ℂ) • A.beta + A.hop)ᴴ = _
  rw [conjTranspose_add,conjTranspose_smul,A.betaHermitian.eq,A.hopHermitian.eq]
  simp [GradedHopping.hamiltonian]

theorem GradedHopping.hamiltonian_square (A : GradedHopping ι) (m : ℝ) :
    A.hamiltonian m * A.hamiltonian m = ((m^2:ℝ):ℂ) • (1 : Matrix ι ι ℂ) + A.hop*A.hop := by
  unfold hamiltonian
  rw [add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,A.involution,
    smul_mul_assoc,mul_smul_comm,A.odd,smul_neg]
  push_cast
  rw [pow_two]
  abel

theorem GradedHopping.symbol_adjoint (A : GradedHopping ι) (m ξ : ℝ) :
    (A.symbol m ξ)ᴴ = (-(I*ξ)) • (1 : Matrix ι ι ℂ) + A.hamiltonian m := by
  rw [symbol,conjTranspose_add,conjTranspose_smul,conjTranspose_one,(A.hamiltonian_hermitian m).eq]
  simp [star_mul',mul_comm]

theorem GradedHopping.symbol_square (A : GradedHopping ι) (m ξ : ℝ) :
    (A.symbol m ξ)ᴴ * A.symbol m ξ =
      ((ξ^2+m^2:ℝ):ℂ) • (1 : Matrix ι ι ℂ) + A.hopᴴ*A.hop := by
  rw [A.symbol_adjoint,symbol,add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,
    smul_smul,one_mul,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,A.hamiltonian_square,A.hopHermitian.eq]
  have hsc : -(I*ξ)*(I*ξ) = (ξ:ℂ)^2 := by
    ring_nf
    simp [I_sq]
  rw [hsc,neg_smul,Complex.ofReal_add,add_smul]
  simp only [Complex.ofReal_pow]
  abel

private theorem matrix_norm_square (P : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖slotOp P x‖^2 = (⟪x,slotOp (Pᴴ*P) x⟫_ℂ).re := by
  rw [(slotOp P).apply_norm_sq_eq_inner_adjoint_right]
  simp only [map_mul,←star_eq_conjTranspose,map_star]
  rfl

/-- The coercivity estimate retains the nonnegative hopping norm, including
when `T` has a nontrivial kernel or degenerate singular values. -/
theorem GradedHopping.carrier_norm_square (A : GradedHopping ι) (m ξ : ℝ) (x : EuclideanSpace ℂ ι) :
    ‖slotOp (A.symbol m ξ) x‖^2 =
      (ξ^2+m^2)*‖x‖^2 + ‖slotOp A.hop x‖^2 := by
  rw [matrix_norm_square,matrix_norm_square A.hop,A.symbol_square,map_add,map_smul,map_one]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_add_right,inner_smul_right,Complex.add_re,inner_self_eq_norm_sq_to_K]
  norm_cast
  simp [pow_two, Complex.mul_re, Complex.mul_im]

private theorem GradedHopping.carrier_lower (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ : ℝ)
    (x : EuclideanSpace ℂ ι) :
    Real.sqrt (ξ^2+m^2)*‖x‖ ≤ ‖slotOp (A.symbol m ξ) x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),A.carrier_norm_square]
  linarith [sq_nonneg ‖slotOp A.hop x‖]

theorem GradedHopping.symbol_unit (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ : ℝ) :
    IsUnit (A.symbol m ξ) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let x := WithLp.toLp 2 (u-v)
  have hx : slotOp (A.symbol m ξ) x = 0 := by
    simp [x,Matrix.toEuclideanCLM_toLp,huv]
  have h := A.carrier_lower hm ξ x
  rw [hx,norm_zero] at h
  have hroot : 0 < Real.sqrt (ξ^2+m^2) := Real.sqrt_pos.mpr (by positivity)
  have hzero : x=0 := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hroot) (norm_nonneg _))
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hzero)

theorem GradedHopping.resolvent_inverse (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ : ℝ) :
    A.symbol m ξ * A.resolvent m ξ = 1 ∧ A.resolvent m ξ * A.symbol m ξ = 1 := by
  rw [resolvent,Matrix.nonsing_inv_eq_ringInverse]
  exact ⟨Ring.mul_inverse_cancel _ (A.symbol_unit hm _),Ring.inverse_mul_cancel _ (A.symbol_unit hm _)⟩

theorem GradedHopping.resolvent_bound (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ : ℝ) :
    ‖A.resolvent m ξ‖ ≤ twoBandFrequencyBound m ξ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold twoBandFrequencyBound; positivity)
  intro x
  let y := slotOp (A.resolvent m ξ) x
  have h := A.carrier_lower hm ξ y
  have hy : slotOp (A.symbol m ξ) y = x := by
    change (slotOp (A.symbol m ξ) * slotOp (A.resolvent m ξ)) x = x
    rw [←map_mul,(A.resolvent_inverse hm ξ).1,map_one,ContinuousLinearMap.one_apply]
  rw [hy] at h
  apply (le_inv_mul_iff₀' (Real.sqrt_pos.mpr (by positivity : 0 < ξ^2+m^2))).mpr
  simpa only [mul_comm] using h

end UV.SectorPlane

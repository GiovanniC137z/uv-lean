import UV.ZeroKuboLedger

/-! Uniform constants for the radial argument. The Schur exponent is chosen from the kernel and mass alone. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

structure Rates where
  b : ℝ
  K : ℝ
  s : ℝ
  H : ℝ
  b0 : 0≤b
  K0 : 0≤K
  s0 : 0<s
  s1 : s≤1
  pert : s*b*K ≤ 1/2
  H0 : 0≤H

def scaleRate (b K : ℝ) := (2*(1+b*K))⁻¹
omit [Fintype I] [DecidableEq I] in
theorem exists_rate {b K : ℝ} (hb : 0≤b) (hK : 0≤K) :
    0<scaleRate b K ∧ scaleRate b K≤1 ∧ scaleRate b K*b*K≤1/2 := by
  unfold scaleRate
  refine ⟨by positivity,inv_le_one_of_one_le₀ (by nlinarith),?_⟩
  rw [mul_assoc,mul_comm (2*(1+b*K))⁻¹,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

variable (D : Rates) (M : Mesh I)
def bare := D.b • shell M 3
def dressed := resolvent M D.s D.b D.K
def single := 1+reserve D.b D.K*D.H
def pair := single D*(D.b*D.H)*single D
def rate := bill (single D) (pair D)

omit [Fintype I] [DecidableEq I] in
theorem rate_nonneg : 0≤rate D := by
  have h₁ := reserve_pos D.b0 D.K0
  have h₂ := D.b0
  have h₃ := D.H0
  unfold rate bill pair single
  positivity

omit [DecidableEq I] in
theorem paid_bare (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (bare D M) (D.b*D.H) :=
  (paid_shell D.H0 (row_weaken M hH (show D.s/2 ≤ 3-D.s/2 by linarith [D.s1]))).scale D.b0

theorem paid_dressed (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (dressed D M) (single D) :=
  (paid_one M _).add ((paid_shell D.H0
    (row_weaken M hH (show D.s/2≤D.s-D.s/2 by linarith))).scale
      (reserve_pos D.b0 D.K0))

theorem paid_pair (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (dressed D M*bare D M*dressed D M) (pair D) := by
  have h := paid_dressed D M hH
  have h' := half_pos D.s0
  exact (h.mul (paid_bare D M hH) h'.le).mul h h'.le

omit [Fintype I] in
theorem mirror_dressed : Mirror (dressed D M) := by
  intro i j
  simp only [dressed,resolvent,Matrix.add_apply,Matrix.smul_apply,shell_symm M D.s i j,
    Matrix.one_apply]
  by_cases h : i=j
  · subst j;rfl
  rw [if_neg (Ne.symm h),if_neg h]

theorem mirror_pair : Mirror (dressed D M*bare D M*dressed D M) := by
  let S := dressed D M
  let P := bare D M
  have h : Sᵀ=S := by ext i j;exact mirror_dressed D M i j
  have k : Pᵀ=P := by
    ext i j
    simp only [P,bare,Matrix.transpose_apply,Matrix.smul_apply,shell_symm M 3 i j]
  have he : (S*P*S)ᵀ=S*P*S := by
    rw [transpose_mul,transpose_mul,h,k,Matrix.mul_assoc]
  intro i j
  exact congrArg (fun x : Table I => x i j) he

end UV.SlabPhoton.FiniteHop

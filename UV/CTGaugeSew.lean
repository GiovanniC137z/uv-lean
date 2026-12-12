import UV.CTRootedRadial
import UV.CTOpenInverse
import UV.ContinueTwoBandGradedGaugeMode

/-! Source-dependent similarity in the position representation. The
endpoint phases are functions of the same source as the entire matrix.
All identities hold before evaluation of mixed source derivatives. -/
noncomputable section
namespace UV.SectorPlane
open Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology

section
variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix J J ℂ

/-- Equal-charge position multiplication. Multiple slots may have
the same position, including coincident vertices in a marked word. -/
def ctCharge (Y : J→ThinCurrentPlane) (α : ThinCurrentPlane→ℝ) (i : J) :=
  wilsonGaugePhase α (Y i)

omit [Fintype J] [DecidableEq J] in
theorem ct_charge_ne (Y : J→ThinCurrentPlane) (α : ThinCurrentPlane→ℝ) (i : J) :
    ctCharge Y α i ≠ 0 := Complex.exp_ne_zero _

def ctConjugate (Y : J→ThinCurrentPlane) (α : ThinCurrentPlane→ℝ) (A : Mat) : Mat :=
  diagonal (fun i => (ctCharge Y α i)⁻¹) * A * diagonal (ctCharge Y α)

variable (Y : J→ThinCurrentPlane) (α : ThinCurrentPlane→ℝ)

theorem ct_conjugate_entry (A : Mat) (i j : J) :
    ctConjugate Y α A i j=(ctCharge Y α i)⁻¹*A i j*ctCharge Y α j := by
  rw [ctConjugate,mul_diagonal,diagonal_mul]

private theorem cancel :
    diagonal (ctCharge Y α)*diagonal (fun i => (ctCharge Y α i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal]
  simp only [fun i => mul_inv_cancel₀ (ct_charge_ne Y α i),diagonal_one]

private theorem reverse_cancel :
    diagonal (fun i => (ctCharge Y α i)⁻¹)*diagonal (ctCharge Y α) = 1 := by
  rw [diagonal_mul_diagonal]
  simp only [fun i => inv_mul_cancel₀ (ct_charge_ne Y α i),diagonal_one]

theorem ct_conjugate_mul (A B : Mat) :
    ctConjugate Y α A * ctConjugate Y α B=ctConjugate Y α (A*B) := by
  unfold ctConjugate
  simp only [mul_assoc]
  rw [←mul_assoc (diagonal (ctCharge Y α)) (diagonal _),cancel,one_mul]

theorem ct_conjugate_inv (A : Mat) :
    (ctConjugate Y α A)⁻¹=ctConjugate Y α A⁻¹ := by
  unfold ctConjugate
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv (cancel Y α),
    Matrix.inv_eq_right_inv (reverse_cancel Y α),mul_assoc]

theorem ct_conjugate_det (A : Mat) : (ctConjugate Y α A).det=A.det := by
  rw [ctConjugate,det_mul,det_mul,mul_comm _ A.det,mul_assoc,←det_mul,reverse_cancel,det_one,mul_one]

theorem ct_conjugate_diag (A : Mat) (i : J) : ctConjugate Y α A i i=A i i := by
  rw [ct_conjugate_entry,mul_right_comm,inv_mul_cancel₀ (ct_charge_ne _ _ _),one_mul]

theorem ct_conjugate_trace (A : Mat) : (ctConjugate Y α A).trace=A.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,ct_conjugate_diag]

/-- All links of a position kernel undergo the same similarity.
A scalar-free onsite term is allowed on any equal-position block. -/
def ctWilsonEntries (Y : J→ThinCurrentPlane) (B : WilsonConnection) (A : Mat) : Mat :=
  Matrix.of fun i j => wilsonLinkPhase B (Y i) (Y j-Y i)*A i j

theorem ct_wilson_conjugate {B : WilsonConnection} (hB : Continuous B)
    (hc : ContDiff ℝ 1 α) (A : Mat) :
    ctWilsonEntries Y (fun y => B y+fderiv ℝ α y) A =
      ctConjugate Y α (ctWilsonEntries Y B A) := by
  ext i j
  simp only [ct_conjugate_entry,ctWilsonEntries,Matrix.of_apply,wilson_link_gauge_covariant hB hc,
    add_sub_cancel,ctCharge]
  ring

theorem ct_conjugate_pencil (A B : Mat) (z : ℂ) :
    ctConjugate Y α A+z • ctConjugate Y α B=ctConjugate Y α (A+z • B) := by
  simp only [ctConjugate,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]

theorem ct_compensated_entry (A : Mat) (i j : J) :
    (ctCharge Y α i*(ctCharge Y α j)⁻¹) * (ctConjugate Y α A)⁻¹ i j =
      A⁻¹ i j := by
  rw [ct_conjugate_inv,ct_conjugate_entry]
  field_simp [ct_charge_ne]

end

section
variable {J P : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Mat" => Matrix J J ℂ

def ctGaugeFamily (Y : J→ThinCurrentPlane) (α : P→ThinCurrentPlane→ℝ) (A : P→Mat) :=
  fun s => ctConjugate Y (α s) (A s)

def ctCompensator (Y : J→ThinCurrentPlane) (α : P→ThinCurrentPlane→ℝ) (i j : J) :=
  fun s => ctCharge Y (α s) i*(ctCharge Y (α s) j)⁻¹

variable (Y : J→ThinCurrentPlane) (α : P→ThinCurrentPlane→ℝ)

/-- Invariance of the relative determinant at every interpolation
parameter. Both the temporal denominator and the hopping pencil are
transformed. This equality includes all mixed contact derivatives. -/
theorem ct_relative_gauge_jets (D T : P→Mat) (t : ℝ) (us : List P) :
    ctJet us (fun s => (ctPencil (ctGaugeFamily Y α D) (ctGaugeFamily Y α T) t s).det /
      (ctGaugeFamily Y α D s).det) =
    ctJet us (fun s => (ctPencil D T t s).det / (D s).det) := by
  simp only [ctPencil,ctGaugeFamily,ct_conjugate_pencil,ct_conjugate_det]

theorem ct_jacobi_gauge_jets {D T : P→Mat} (hD : ContDiff ℝ ∞ D)
    (hT : ContDiff ℝ ∞ T) (us : List P) {s : P} (hu : IsUnit (D s)) :
    ctJet us (ctJacobi (ctGaugeFamily Y α D) (ctGaugeFamily Y α T)) s =
      ((CTVariation.mixed us).eval D T s).trace := by
  have eq : ctJacobi (ctGaugeFamily Y α D) (ctGaugeFamily Y α T) = ctJacobi D T := by
    funext x
    rw [ctJacobi_trace,ctJacobi_trace]
    simp only [ctGaugeFamily,ct_conjugate_inv,ct_conjugate_mul,ct_conjugate_trace]
  rw [eq,ctJacobi_mixed hD hT us hu]

/-- The inverse matrix element is restored by both external factors
inside the source derivatives. No separate endpoint term is dropped. -/
theorem ct_open_gauge_jets (D : P→Mat) (i j : J) (us : List P) :
    ctJet us (fun s => (ctCompensator Y α i j s • (ctGaugeFamily Y α D s)⁻¹) i j) =
      ctJet us (fun s => (D s)⁻¹ i j) := by
  simp only [ctCompensator,ctGaugeFamily,Matrix.smul_apply,smul_eq_mul,ct_compensated_entry]

/-- Explicit complete-vertex expansion of the compensated open inverse.
The matrix jet is formed before selecting its two external slots. -/
theorem ct_open_compensated_variation (D : P→Mat) (i j : J) (us : List P)
    (hD : ContDiff ℝ ∞ (ctGaugeFamily Y α D)) (ha : ContDiff ℝ ∞ (ctCompensator Y α i j))
    {x : P} (hu : IsUnit (D x)) :
    ctJet us (fun s => ctCompensator Y α i j s • (ctGaugeFamily Y α D s)⁻¹) x =
      (CTVariation.mixed us).eval (ctGaugeFamily Y α D)
        (fun s => ctCompensator Y α i j s • (1:Mat)) x := by
  apply ct_inverse_phase_jet hD ha
  rwa [Matrix.isUnit_iff_isUnit_det,ctGaugeFamily,ct_conjugate_det,←Matrix.isUnit_iff_isUnit_det]

end
end UV.SectorPlane

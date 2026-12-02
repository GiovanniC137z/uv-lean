import UV.LorentzCurrentTrace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual two on-shell four-vectors associated with the axial
two-particle measure, and their unit-vertex current trace. -/
noncomputable section
open scoped BigOperators

namespace UV

abbrev QEDAxialMomentum := ℝ × EuclideanSpace ℝ (Fin 2)

def qedAxialPositiveParticle (m : ℝ) (q : QEDAxialMomentum) : Fin 4 → ℝ :=
  ![Real.sqrt (q.1^2+‖q.2‖^2+m^2),q.1,q.2 0,q.2 1]

def qedAxialNegativeParticle (m p : ℝ) (q : QEDAxialMomentum) : Fin 4 → ℝ :=
  ![Real.sqrt ((p-q.1)^2+‖q.2‖^2+m^2),p-q.1,-q.2 0,-q.2 1]

def qedAxialPairEnergy (m p : ℝ) (q : QEDAxialMomentum) : ℝ :=
  Real.sqrt (q.1^2+‖q.2‖^2+m^2)+Real.sqrt ((p-q.1)^2+‖q.2‖^2+m^2)

theorem qed_transverse_norm_sq (y : EuclideanSpace ℝ (Fin 2)) :
    ‖y‖^2=(y 0)^2+(y 1)^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem qed_axial_positive_shell (m : ℝ) (q : QEDAxialMomentum) :
    feynmanLorentzSquare (qedAxialPositiveParticle m q)=m^2 := by
  change Real.sqrt (q.1^2+‖q.2‖^2+m^2)^2-q.1^2-(q.2 0)^2-(q.2 1)^2=m^2
  rw [Real.sq_sqrt (by positivity), qed_transverse_norm_sq]
  ring

theorem qed_axial_negative_shell (m p : ℝ) (q : QEDAxialMomentum) :
    feynmanLorentzSquare (qedAxialNegativeParticle m p q)=m^2 := by
  change Real.sqrt ((p-q.1)^2+‖q.2‖^2+m^2)^2-(p-q.1)^2-(-q.2 0)^2-(-q.2 1)^2=m^2
  rw [Real.sq_sqrt (by positivity), qed_transverse_norm_sq]
  ring

theorem qed_axial_total_vector (m p : ℝ) (q : QEDAxialMomentum) :
    qedAxialPositiveParticle m q+qedAxialNegativeParticle m p q =
      ![qedAxialPairEnergy m p q,p,0,0] := by
  funext i
  fin_cases i <;> simp [qedAxialPositiveParticle, qedAxialNegativeParticle, qedAxialPairEnergy]

theorem qed_axial_total_invariant (m p : ℝ) (q : QEDAxialMomentum) :
    feynmanLorentzSquare (qedAxialPositiveParticle m q+qedAxialNegativeParticle m p q) =
      qedAxialPairEnergy m p q^2-p^2 := by
  rw [qed_axial_total_vector]
  simp [feynmanLorentzSquare]

theorem qed_axial_current_trace (m p : ℝ) (q : QEDAxialMomentum) :
    (∑ μ : Fin 4, lorentzMetricDiagonal μ*unitVertexCurrentTensor m
        (qedAxialPositiveParticle m q) (qedAxialNegativeParticle m p q) μ μ) =
      (-4*(qedAxialPairEnergy m p q^2-p^2+2*m^2) : ℝ) :=
  unitVertexCurrentTensor_two_particle_trace m _ _ _
    (qed_axial_positive_shell m q) (qed_axial_negative_shell m p q)
    (qed_axial_total_invariant m p q)

/-- Contraction of the stated Lorentzian transverse tensor fixes the
scalar projection factor -1/(3s); the optical imaginary-part factor is 1/2. -/
theorem lorentz_transverse_scalar_contraction (P : Fin 4 → ℝ) (s : ℝ) (A : ℂ)
    (hP : feynmanLorentzSquare P=s) :
    (∑ μ : Fin 4, lorentzMetricDiagonal μ*
      (((P μ : ℂ)*(P μ : ℂ)-(s : ℂ)*lorentzMetricDiagonal μ)*A)) =
      (-3*(s : ℂ))*A := by
  have hs : (∑ μ : Fin 4, lorentzMetricDiagonal μ*(P μ : ℂ)^2)=(s : ℂ) := by
    rw [lorentzClifford_invariant,hP]
  simp [lorentzMetricDiagonal, Fin.sum_univ_succ] at hs ⊢
  linear_combination A*hs

end UV

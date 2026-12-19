import UV.ContinueRadialPhotonSpread
import Mathlib.Tactic

/-! Weak single-frequency obstruction. All unbounded operations act on
the invariant test space. No regularity of the ground vector is used. -/
noncomputable section
open MeasureTheory
namespace UV.RadialPhoton

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Y multiplies by the mode coordinate, D differentiates it, B multiplies
by radial stiffness and R acts on the remaining variables. -/
structure PhotonTests (T : Type*) [AddCommGroup T] [Module ℝ T] where
  Y : T →ₗ[ℝ] T
  D : T →ₗ[ℝ] T
  B : T →ₗ[ℝ] T
  R : T →ₗ[ℝ] T
  dy : ∀ x, D (Y x) = Y (D x) + x
  byComm : ∀ x, B (Y x) = Y (B x)
  db : ∀ x, D (B x) = B (D x)
  ry : ∀ x, R (Y x) = Y (R x)
  rd : ∀ x, R (D x) = D (R x)

namespace PhotonTests
variable (a : PhotonTests T)

def ham (x : T) := (-(1/2 : ℝ)) • a.D (a.D x) +
  (1/2 : ℝ) • a.B (a.Y (a.Y x)) + a.R x

theorem ham_y (x : T) : a.ham (a.Y x) = a.Y (a.ham x) - a.D x := by
  simp only [ham,a.dy,a.byComm,a.ry,map_add,map_smul]
  module

theorem ham_d (x : T) : a.ham (a.D x) = a.D (a.ham x) - a.B (a.Y x) := by
  simp only [ham,a.db,a.dy,a.byComm,a.rd,map_add,map_smul]
  module

/-- Two weak commutators yield the stiffness equation even on tests
that do not vanish at y = 0. -/
theorem weak_stiffness (ψ : T →ₗ[ℝ] ℝ) (E ν : ℝ)
    (ground : ∀ x, ψ (a.ham x) = E * ψ x)
    (single : ∀ x, ψ (a.Y (a.ham x)) = (E+ν) * ψ (a.Y x)) :
    ∀ x, ψ (a.B x) = ν^2 * ψ x := by
  have d (x) : ψ (a.D x) = ν * ψ (a.Y x) := by
    have h := ground (a.Y x)
    rw [a.ham_y,map_sub,single] at h
    linarith
  have y (x) : ψ (a.B (a.Y x)) = ν^2 * ψ (a.Y x) := by
    have h := ground (a.D x)
    rw [a.ham_d,map_sub,d,single,d] at h
    linarith
  intro x
  have h := d (a.B (a.Y x))
  rw [a.db,a.dy,map_add,map_add,←a.byComm,y,y] at h
  have g := d (a.Y x)
  rw [a.dy,map_add] at g
  linear_combination h - ν^2 * g

/-- A separating weak realization of the radial state space excludes
a single excitation gap. Only the stiffness must act on the states.
The Hamiltonian and coordinate derivatives still act solely on tests. -/
theorem no_single_gap {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {e k : ℝ} (he : e ≠ 0) (hk : 0 < k) (ρ : Measure ℝ) (hac : ρ ≪ volume)
    (repr : V →ₗ[ℝ] (ℝ → H)) (pair : V →ₗ[ℝ] (T →ₗ[ℝ] ℝ))
    (sep : Function.Injective pair) (B : V →ₗ[ℝ] V)
    (mult : ∀ v, ∀ᵐ r ∂ρ, repr (B v) r = radialStiffness e k r • repr v r)
    (dual : ∀ v x, pair (B v) x = pair v (a.B x))
    (v : V) (hn : (∫ r, ‖repr v r‖^2 ∂ρ) = 1)
    (E : ℝ) (ground : ∀ x, pair v (a.ham x) = E * pair v x) :
    ¬ ∃ ν : ℝ, ∀ x, pair v (a.Y (a.ham x)) = (E+ν) * pair v (a.Y x) := by
  rintro ⟨ν,h⟩
  have eq : B v = ν^2 • v := by
    apply sep
    ext x
    rw [dual,a.weak_stiffness (pair v) E ν ground h,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply radial_stiffness_no_normalized_state he hk ρ hac (repr v) ν hn
  filter_upwards [mult v] with r hr
  rw [eq,map_smul,Pi.smul_apply] at hr
  rw [sub_smul,hr,sub_self]

/-- Under a weak spectral representation, no frequency carries the whole law. -/
theorem spectral_spread {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {e k : ℝ} (he : e ≠ 0) (hk : 0 < k) (ρ : Measure ℝ) (hac : ρ ≪ volume)
    (repr : V →ₗ[ℝ] (ℝ → H)) (pair : V →ₗ[ℝ] (T →ₗ[ℝ] ℝ))
    (sep : Function.Injective pair) (B : V →ₗ[ℝ] V)
    (mult : ∀ v, ∀ᵐ r ∂ρ, repr (B v) r = radialStiffness e k r • repr v r)
    (dual : ∀ v x, pair (B v) x = pair v (a.B x))
    (v : V) (hn : (∫ r, ‖repr v r‖^2 ∂ρ) = 1)
    (E : ℝ) (ground : ∀ x, pair v (a.ham x) = E * pair v x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : T → ℝ → ℝ)
    (coord : ∀ x, pair v (a.Y x) = ∫ w, f x w ∂μ)
    (energy : ∀ x, pair v (a.Y (a.ham x)) = ∫ w, (E+w)*f x w ∂μ)
    (ν : ℝ) : ¬ ∀ᵐ w ∂μ, w = ν := by
  intro h
  apply a.no_single_gap he hk ρ hac repr pair sep B mult dual v hn E ground
  refine ⟨ν,fun x => ?_⟩
  rw [energy,coord,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with w hw
  rw [hw]

end PhotonTests
end UV.RadialPhoton

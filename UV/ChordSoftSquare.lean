import UV.ContinueRelativeSoftTrace

/-! Cartesian trace of the matrix square in the large-mass soft response.
The trace of Dh vanishes only after integration. -/
noncomputable section
namespace UV.RelativeSoft
open UV.SectorPlane MeasureTheory Set Real Filter
open scoped Topology

local instance chordSquareMeasurable : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance chordSquareBorel : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

open private splitAlong soft_chord_split split_along_mul split_along_trace from UV.ContinueRelativeSoftTrace

def chordTracePower (σ : ℝ) (n : ℕ) (k : EuclideanPlaneMomentum) : ℝ :=
  LinearMap.trace ℝ EuclideanPlaneMomentum ((softChordDifferential σ k).toLinearMap ^ n)

private theorem radial_eval {σ : ℝ} (hs : 0<σ)
    (F : EuclideanPlaneMomentum → ℝ) (f g : ℝ → ℝ)
    (hf : ∀ k, k ≠ 0 → F k = f (σ^2*‖k‖^2))
    (hg : ∀ y, y*f y = g y) (hi : IntegrableOn g (Ioi 0)) :
    Integrable F ∧ (∫ k, F k) = π^2/σ^4 * ∫ y in Ioi (0:ℝ), g y := by
  let v := fun r : ℝ => f (σ^2*r^2)
  have h0 : ∀ᵐ k ∂(volume : Measure EuclideanPlaneMomentum), k ≠ 0 :=
    ae_iff.mpr (by simpa only [not_ne_iff, setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure EuclideanPlaneMomentum)) (0 : EuclideanPlaneMomentum)))
  have he : F =ᵐ[volume] (fun k => v ‖k‖) := h0.mono hf
  have changeVar (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      r^3*v r = (1/(2*σ^4))*(|2*σ^2*r| • g (σ^2*r^2)) := by
    have : 0<r := hr
    rw [abs_of_pos (by positivity),smul_eq_mul,←hg]
    unfold v
    field_simp
  constructor
  · apply Integrable.congr _ he.symm
    apply (integrable_fun_norm_addHaar volume).mpr
    have hi' := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun r _ => (squared_radius_derivative σ r).hasDerivWithinAt)
      (squared_radius_injective hs) g
    rw [squared_radius_image hs] at hi'
    have hh : IntegrableOn (fun r => r^3*v r) (Ioi 0) :=
      ((hi'.mp hi).const_mul (1/(2*σ^4))).congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => (changeVar r hr).symm)
    simpa only [soft_momentum_finrank,show (4:ℕ)-1=3 by decide,smul_eq_mul] using hh
  · have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun r _ => (squared_radius_derivative σ r).hasDerivWithinAt) (squared_radius_injective hs) g
    rw [squared_radius_image hs] at h
    rw [integral_congr_ae he,soft_four_volume_radial,setIntegral_congr_fun measurableSet_Ioi changeVar,
      integral_const_mul,←h]
    ring

theorem integrated_chord_trace {σ : ℝ} (hs : 0<σ) :
    Integrable (chordTracePower σ 1) ∧ (∫ k, chordTracePower σ 1 k) = 0 := by
  have h := exp_monomial_integrable zero_lt_one
  have q := radial_eval hs (chordTracePower σ 1)
    (fun y => 3*tangentialChord y + radialChord y)
    (fun y => 4 * expMonomial 1 1 y - 2 * expMonomial 1 2 y)
    (fun k hk => by rw [chordTracePower,pow_one,soft_chord_split σ hk,split_along_trace])
    (fun y => by simp only [expMonomial,tangentialChord,radialChord,one_mul]; ring)
    (((h 1).const_mul 4).sub ((h 2).const_mul 2))
  refine ⟨q.1,q.2.trans ?_⟩
  rw [integral_sub ((h 1).const_mul 4) ((h 2).const_mul 2),integral_const_mul,integral_const_mul,
      exp_monomial_integral zero_lt_one,exp_monomial_integral zero_lt_one]
  norm_num [Nat.factorial]

private theorem square_matrix_radial (σ : ℝ) (k : EuclideanPlaneMomentum) (hk : k ≠ 0) :
    chordTracePower σ 2 k = 3*tangentialChord (σ^2*‖k‖^2)^2 + radialChord (σ^2*‖k‖^2)^2 := by
  simp only [chordTracePower,soft_chord_split σ hk,pow_two,split_along_mul,split_along_trace]

private def moment (n : ℕ) (y : ℝ) := 4 * expMonomial 2 n y

private theorem moment_integrable (n : ℕ) : IntegrableOn (moment n) (Ioi 0) :=
  (exp_monomial_integrable zero_lt_two n).const_mul _

private theorem moment_value (n : ℕ) :
    (∫ y in Ioi (0:ℝ), moment n y) = 4 * ((n.factorial:ℝ) / 2^(n+1)) := by
  unfold moment
  rw [integral_const_mul,exp_monomial_integral zero_lt_two]

private theorem square_moment :
    let g := fun y => moment 1 y - moment 2 y + moment 3 y
    IntegrableOn g (Ioi 0) ∧ (∫ y in Ioi (0:ℝ), g y) = 3/2 := by
  have a : IntegrableOn (fun y => moment 1 y - moment 2 y) (Ioi 0) :=
    (moment_integrable 1).sub (moment_integrable 2)
  refine ⟨a.add (moment_integrable 3),?_⟩
  dsimp only
  rw [integral_add a (moment_integrable 3),integral_sub (moment_integrable 1) (moment_integrable 2),
    moment_value,moment_value,moment_value]
  norm_num [Nat.factorial]

theorem integrated_chord_square {σ : ℝ} (hs : 0<σ) :
    Integrable (chordTracePower σ 2) ∧ (∫ k, chordTracePower σ 2 k) = 3*π^2/(2*σ^4) := by
  have q := radial_eval hs (chordTracePower σ 2)
    (fun y => 3*tangentialChord y^2 + radialChord y^2)
    (fun y => moment 1 y - moment 2 y + moment 3 y)
    (square_matrix_radial σ)
    (fun y => by
      simp only [moment,expMonomial,tangentialChord,radialChord,show -(2*y) = -y + -y by ring,exp_add]
      ring) square_moment.1
  refine ⟨q.1,q.2.trans ?_⟩
  rw [square_moment.2]
  ring

theorem soft_mass_cartesian_limit (e : ℝ) {σ : ℝ} (hs : 0<σ) :
    let H := e^2 * ((∫ k, chordTracePower σ 2 k) / (2*π)^4)
    Tendsto (fun m : ℝ => m^2 * relativeSoftResponse e m σ) atTop (𝓝 H) ∧
    H = 3*e^2/(32*π^2*σ^4) := by
  dsimp only
  rw [(integrated_chord_square hs).2]
  have hp := Real.pi_ne_zero
  constructor
  · convert relative_soft_response_mass_atTop e hs using 2
    field_simp
    ring
  · field_simp
    ring

end UV.RelativeSoft

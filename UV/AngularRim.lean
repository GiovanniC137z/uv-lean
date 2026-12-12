import UV.SectorPlaneFractionalAngle
import UV.ScalarLineSide
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The scalar pole square on the angular shell. The density in u includes the
normalized polar Jacobian. Every pole in these statements is off the real axis. -/
noncomputable section
namespace UV.SectorPlane.AngularRim
open MeasureTheory Real Set Filter UV.Carrier
open scoped Topology

def side (η t : ℝ) := Complex.I * ((η*t:ℝ):ℂ)
def moment (k : ℕ) (z : ℂ) (u : ℝ) :=
  coneInvariantDensity u • (((u:ℂ)+z)⁻¹)^k
def resolvent (z : ℂ) := ∫ u in Ioo (-1:ℝ) 1, moment 1 z u
def coefficient (η t : ℝ) :=
  (Complex.I * (η : ℂ) - t) / ((1 + t^2) ^ (3/2:ℝ) : ℝ)

theorem side_im {η t : ℝ} (ht : 0 < t) (hη : η^2 = 1) :
    |(side η t).im| = t := by
  have h : |η| = 1 := by rw [←Real.sqrt_sq_eq_abs,hη,Real.sqrt_one]
  simp [side,abs_mul,h,abs_of_pos ht]

theorem density_integrable :
    IntegrableOn coneInvariantDensity (Ioo (-1:ℝ) 1) := by
  by_contra hi
  have h : (∫ u in Ioo (-1:ℝ) 1, coneInvariantDensity u) = 1 :=
    cone_angular_density_mass_one
  rw [integral_undef hi] at h
  exact zero_ne_one h

theorem bound (k : ℕ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : δ ≤ |z.im|) (u : ℝ) :
    ‖moment k z u‖ ≤ ‖coneInvariantDensity u‖ * δ⁻¹^k := by
  have hp : δ ≤ ‖(u:ℂ)+z‖ := hz.trans (by
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using Complex.abs_im_le_norm ((u:ℂ)+z))
  rw [moment,norm_smul,norm_pow,norm_inv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ hδ hp) k) (norm_nonneg _)

theorem integrable (k : ℕ) {z : ℂ} (hz : 0 < |z.im|) :
    IntegrableOn (moment k z) (Ioo (-1:ℝ) 1) := by
  apply (density_integrable.norm.mul_const (|z.im|⁻¹^k)).mono'
  · unfold moment coneInvariantDensity
    fun_prop
  exact .of_forall (bound k hz le_rfl)

theorem simple {η t : ℝ} (ht : 0 < t) (hη : η^2 = 1) :
    resolvent (side η t) = ((t:ℂ)-Complex.I*(η:ℂ))/(√(1+t^2):ℝ)-1 := by
  unfold resolvent moment coneInvariantDensity side
  simp_rw [pow_one]
  exact (cone_angular_density_integral
    (fun u : ℝ => ((u:ℂ)+Complex.I*((η*t:ℝ):ℂ))⁻¹)).symm.trans
      (cone_angular_resolvent_cos ht hη)

theorem exponent (t : ℝ) : (1+t^2)^(3/2:ℝ) = (√(1+t^2))^3 := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Literal normalized u-average with integrability for either orientation. -/
theorem square {η t : ℝ} (ht : 0 < t) (hη : η^2 = 1) :
    IntegrableOn (moment 2 (side η t)) (Ioo (-1:ℝ) 1) ∧
    (∫ u in Ioo (-1:ℝ) 1, moment 2 (side η t) u) = coefficient η t := by
  refine ⟨integrable _ (by rw [side_im ht hη]; exact ht),?_⟩
  rw [coefficient,exponent]
  exact (cone_angular_density_integral
    (fun u : ℝ => (((u:ℂ)+Complex.I*((η*t:ℝ):ℂ))⁻¹)^2)).symm.trans
      (cone_angular_square_cos ht hη)

end UV.SectorPlane.AngularRim

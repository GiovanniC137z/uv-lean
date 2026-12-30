import UV.RemainingSpectralObstruction
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A second mass limit, including the possibility of an infinite first spectral moment. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.SpectralMoment

variable {ρ : Measure ℝ} {a z : ℝ}

def G (ρ : Measure ℝ) (z : ℝ) := ∫ s,1/(z+s) ∂ρ
def loss (ρ : Measure ℝ) (z : ℝ) := z^2*(z⁻¹-G ρ z)
def moment (ρ : Measure ℝ) := ∫⁻ s,ENNReal.ofReal s ∂ρ

theorem ratio (hp : ∀ᵐ s ∂ρ, 0≤s) (hm : ρ univ=1) (hz : 0<z) :
    Integrable (fun s => z*s/(z+s)) ρ ∧ (∫ s,z*s/(z+s) ∂ρ)=loss ρ z := by
  letI : IsProbabilityMeasure ρ := ⟨hm⟩
  have hi := (positiveSpectralCovariance_integrable ρ hp hz).const_mul (z^2)
  have he : (fun s => z*s/(z+s)) =ᵐ[ρ] (fun s => z - z^2*(1/(z+s))) := by
    filter_upwards [hp] with s hs
    have hx := add_pos_of_pos_of_nonneg hz hs
    field_simp
    ring
  refine ⟨((integrable_const z).sub hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub (integrable_const _) hi,integral_const,
    integral_const_mul,measureReal_def,hm,ENNReal.toReal_one,one_smul,loss,G]
  field_simp

theorem moment_limit (hp : ∀ᵐ s ∂ρ, 0≤s) (hm : ρ univ=1) :
    Tendsto (fun z => ENNReal.ofReal (loss ρ z)) atTop (𝓝 (moment ρ)) := by
  let ν := ρ.withDensity ENNReal.ofReal
  have hn : ∀ᵐ s ∂ν, 0≤s := (withDensity_absolutelyContinuous ρ _).ae_le hp
  have he : ν univ=moment ρ := by simp [ν,moment,withDensity_apply]
  rw [← he]
  refine (scaledPositiveSpectralCovariance_limit ν hn).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  obtain ⟨hi,hh⟩ := ratio hp hm hz
  have hnn : 0 ≤ᶠ[ae ρ] (fun s => z*s/(z+s)) := by
    filter_upwards [hp] with s hs
    change 0≤z*s/(z+s)
    positivity
  rw [←hh,ofReal_integral_eq_lintegral_ofReal hi hnn,scaledPositiveSpectralCovariance]
  unfold ν
  rw [
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hp] with s hs
  rw [Pi.mul_apply,← ENNReal.ofReal_mul hs]
  congr 1
  ring

end UV.SpectralMoment

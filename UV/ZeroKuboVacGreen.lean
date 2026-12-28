import UV.ZeroKuboVacOscillator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The unsampled transverse covariance at a nonzero spatial frequency. The time variable ranges over the full carrier line. There is no periodic carrier identification or finite-time cut in the free Green kernel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {κ : ℝ} (hk : 0<κ) {f : ℝ → ℝ} (hf : Integrable f)

def smearing (hk : 0<κ) (f : ℝ → ℝ) : Signal := ∫ t,f t • source hk t
def maxwellKernel (κ t u : ℝ) := exp (-κ*|t-u|)/(2*κ)
def quadratic (κ : ℝ) (f : ℝ → ℝ) :=
  ∫ t, f t * (∫ u,f u * maxwellKernel κ t u)

include hf
theorem smearing_int : Integrable (fun t => f t • source hk t) := by
  apply (hf.norm.mul_const ‖source hk 0‖).mono'
    (hf.aestronglyMeasurable.smul (source_cont hk).aestronglyMeasurable)
  apply ae_of_all
  intro t
  have hn : ‖source hk t‖=‖source hk 0‖ := by
    have h : ‖source hk t‖^2=‖source hk 0‖^2 := by rw [source_sq,source_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [norm_smul,hn]

theorem smearing_inner (X : Signal) :
    ⟪X,smearing hk f⟫=∫ t,f t * ⟪X,source hk t⟫ := by
  have h := (innerSL ℝ X).integral_comp_comm (smearing_int hk hf)
  simp only [innerSL_apply,real_inner_smul_right] at h
  exact h.symm

theorem component_int (X : Signal) :
    Integrable (fun t => f t * ⟪X,source hk t⟫) := by
  have h := (innerSL ℝ X).integrable_comp (smearing_int hk hf)
  simpa only [Function.comp_def,innerSL_apply,real_inner_smul_right] using h

theorem green_norm : ‖smearing hk f‖^2 = quadratic κ f := by
  rw [←real_inner_self_eq_norm_sq,smearing_inner hk hf,quadratic]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [real_inner_comm,smearing_inner hk hf]
  simp only [green,maxwellKernel]

end UV.SlabPhoton.Vacuum

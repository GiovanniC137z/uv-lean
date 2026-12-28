import UV.MagneticRateBands
import UV.ContinueGaugeRootDifferential
import UV.ContinueGaugeRootTrace

/-! Identification of both horizontal readouts per unit four-volume.
The charged oscillator is the self-adjoint extension acting by the
Landau differential expression on smooth compactly supported tests.
Translation of its normalized modes gives the level density for either
sign of the magnetic field. The remaining plane has density dx/(4π) in
the squared transverse momentum x. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.RootMagnetic

variable (m : Medium) {t b : ℝ}

theorem landau_coordinates (hb : b≠0) :
    ∃ (B : HilbertBasis ℕ ℂ LebesgueFiber) (H : LebesgueFiber →ₗ.[ℂ] LebesgueFiber),
      IsSelfAdjoint H ∧
      (∀ n,⇑(B n) =ᵐ[volume] normalizedLandauMode |b| n) ∧
      (∀ f g : LebesgueFiber,(f,g) ∈ H.graph ↔
        ∀ n,⟪B n,g⟫_ℂ = (level b n : ℂ)*⟪B n,f⟫_ℂ) ∧
      (∀ (f : ℝ → ℂ) (_ : ContDiff ℝ 2 f) (_ : HasCompactSupport f),
        ∃ v w : LebesgueFiber, ⇑v =ᵐ[volume] f ∧ ⇑w =ᵐ[volume] landauDifferential |b| f ∧
          (v,w) ∈ H.graph) ∧
      ∀ x n,(∫ k : ℝ, ‖normalizedLandauMode |b| n (x+k/b)‖^2/(2*π))=|b|/(2*π) := by
  have hp := abs_pos.mpr hb
  obtain ⟨B,H,hH,he,hg,hd⟩ := magnetic_fiber_operator hp
  exact ⟨B,H,hH,he,hg,hd,fun x n =>
    root_landau_level_density b x _ (root_landau_mode_norm hp n)⟩

def byLevel (m : Medium) (b t : ℝ) (n : ℕ) : NOp :=
  ∫ x,fibre m (level b n+x) t ∂planeMeasure

theorem byLevel_heat (hb : b≠0) (ht : 0<t) :
    Summable (fun n => ‖byLevel m b t n‖) ∧
    bandHeat m (horizontal b) t=(|b|/(2*π)/(4*π)) • ∑' n,byLevel m b t n := by
  let μ := (Measure.count : Measure ℕ).prod planeMeasure
  let w : ℕ × ℝ → ℝ := fun z => level b z.1+z.2
  have hw : Measurable w :=
    ((measurable_of_countable (level b)).comp measurable_fst).add measurable_snd
  let F := fun x => fibre m x t
  have hi : Integrable F (μ.map w) := fibre_integrable m (fieldBand hb) ht
  have hf := (integrable_map_measure hi.aestronglyMeasurable hw.aemeasurable).mp hi
  have hs : Integrable (byLevel m b t) Measure.count := hf.integral_prod_left
  refine ⟨integrable_count_iff.mp hs,?_⟩
  have hh : horizontal b=fieldBand hb := by simp [horizontal,hb]
  rw [hh]
  change (|b|/(2*π)/(4*π)) • (∫ x,F x ∂μ.map w)=_
  rw [integral_map hw.aemeasurable hi.aestronglyMeasurable]
  change (|b|/(2*π)/(4*π)) • (∫ z,(F ∘ w) z ∂μ)=_
  rw [integral_prod _ hf]
  change (|b|/(2*π)/(4*π)) • (∫ n,byLevel m b t n ∂Measure.count)=_
  rw [integral_countable' hs]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]

theorem two_planes (ht : 0<t) :
    bandHeat m (horizontal 0) t=(4*π)⁻¹^2 •
      ∫ y,∫ x,fibre m (y+x) t ∂planeMeasure ∂planeMeasure := by
  let μ := planeMeasure.prod planeMeasure
  let w : ℝ × ℝ → ℝ := fun z => z.1+z.2
  have hw : Measurable w := measurable_fst.add measurable_snd
  let F := fun x => fibre m x t
  have hi : Integrable F (μ.map w) := fibre_integrable m freeBand ht
  have hf := (integrable_map_measure hi.aestronglyMeasurable hw.aemeasurable).mp hi
  have hh : horizontal 0=freeBand := by simp [horizontal]
  rw [hh]
  change (4*π)⁻¹^2 • (∫ x,F x ∂μ.map w)=_
  rw [integral_map hw.aemeasurable hi.aestronglyMeasurable]
  exact congrArg ((4*π)⁻¹^2 • ·) (integral_prod _ hf)

end UV.HorizontalField

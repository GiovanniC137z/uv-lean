import UV.ExpandedNormalWordIntegralRadial
import UV.ContinueNetworkTonelli
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The arbitrary-power radial coordinate change on the full finite
product measure, followed by the exact cyclic Green-word identity.
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace UV.ExpandedNormalWord

open UV.RoughCurvature

theorem measurable_collarDepth : Measurable collarDepth := by
  unfold collarDepth
  fun_prop

theorem measurable_depthVertexWeight (p : ℝ) : Measurable (depthVertexWeight p) := by
  unfold depthVertexWeight
  fun_prop

theorem measurable_collarModeGreen (j : ℤ) :
    Measurable (fun x : ℝ × ℝ => collarModeGreen j x.1 x.2) := by
  unfold collarModeGreen
  split_ifs <;> fun_prop

theorem measurable_collarModeGreen_coordinates {B : Type*} (j : ℤ) (a b : B) :
    Measurable (fun x : B → ℝ => collarModeGreen j (x a) (x b)) := by
  unfold collarModeGreen
  split_ifs <;> fun_prop

def radialPowerMeasure (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    (fun r => ENNReal.ofReal (r ^ (4 - p)))

def depthPowerMeasure (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun z => ENNReal.ofReal (depthVertexWeight p z))

instance radialPowerMeasure_sigmaFinite (p : ℝ) : SigmaFinite (radialPowerMeasure p) := by
  unfold radialPowerMeasure
  infer_instance

instance depthPowerMeasure_sigmaFinite (p : ℝ) : SigmaFinite (depthPowerMeasure p) := by
  unfold depthPowerMeasure
  infer_instance

/-- Exact pushforward of the original radial vertex measure. -/
theorem radialPowerMeasure_map (p : ℝ) :
    (radialPowerMeasure p).map collarDepth = depthPowerMeasure p := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_collarDepth]
  unfold radialPowerMeasure depthPowerMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _
      (f := fun r => ENNReal.ofReal (r ^ (4 - p)))
      (g := fun r => f (collarDepth r)) (by fun_prop)
      (hf.comp measurable_collarDepth),
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun z => ENNReal.ofReal (depthVertexWeight p z)) (g := f)
      (measurable_depthVertexWeight p).ennreal_ofReal hf]
  exact radial_change_arbitrary_power p f

/-- A finite product of absolutely continuous real measures has the
product density. The assertion follows from Tonelli on rectangles. -/
theorem pi_withDensity_real {B : Type*} [Fintype B]
    (μ : B → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (w : B → ℝ → ℝ) (hw : ∀ i, Measurable (w i)) :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (w i x))) =
      (Measure.pi μ).withDensity (fun x => ∏ i, ENNReal.ofReal (w i (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    Measure.restrict_pi_pi,
    UV.network_lintegral_fintype_prod _ _ (fun i => (hw i).ennreal_ofReal)]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- The exact coordinate change simultaneously at every vertex. -/
theorem product_radial_change {B : Type*} [Fintype B]
    (p : B → ℝ) (F : (B → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r, F (fun i => collarDepth (r i))
      ∂Measure.pi (fun i => radialPowerMeasure (p i))) =
      ∫⁻ z, F z ∂Measure.pi (fun i => depthPowerMeasure (p i)) := by
  have hmap (i : B) :
      SigmaFinite ((radialPowerMeasure (p i)).map collarDepth) := by
    rw [radialPowerMeasure_map]
    infer_instance
  rw [← lintegral_map (g := fun r : B → ℝ => fun i => collarDepth (r i)) hF
    (measurable_pi_lambda _ fun i =>
      measurable_collarDepth.comp (measurable_pi_apply i)),
    Measure.pi_map_pi (fun _ => measurable_collarDepth.aemeasurable)]
  simp_rw [radialPowerMeasure_map]

theorem measurable_depthGreenWord {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) : Measurable (depthGreenWord p mode) := by
  unfold depthGreenWord
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun i _ =>
      (measurable_depthVertexWeight (p i)).comp (measurable_pi_apply i)
  · exact Finset.measurable_prod _ fun i _ =>
      measurable_collarModeGreen_coordinates (mode i) i (i + 1)

theorem radialPowerMeasure_pi {B : Type*} [Fintype B] (p : B → ℝ) :
    Measure.pi (fun i => radialPowerMeasure (p i)) =
      ((volume : Measure (B → ℝ)).restrict
        (Set.pi Set.univ fun _ => Ioo (0 : ℝ) 1)).withDensity
        (fun r => ∏ i, ENNReal.ofReal ((r i) ^ (4 - p i))) := by
  simpa only [radialPowerMeasure, volume_pi, Measure.restrict_pi_pi] using
    pi_withDensity_real (fun _ : B => volume.restrict (Ioo (0 : ℝ) 1))
      (fun i r => r ^ (4 - p i)) (fun _ => by fun_prop)

theorem depthPowerMeasure_pi {B : Type*} [Fintype B] (p : B → ℝ) :
    Measure.pi (fun i => depthPowerMeasure (p i)) =
      ((volume : Measure (B → ℝ)).restrict
        (Set.pi Set.univ fun _ => Ioi (0 : ℝ))).withDensity
        (fun z => ∏ i, ENNReal.ofReal (depthVertexWeight (p i) (z i))) := by
  simpa only [depthPowerMeasure, volume_pi, Measure.restrict_pi_pi] using
    pi_withDensity_real (fun _ : B => volume.restrict (Ioi (0 : ℝ)))
      (fun i z => depthVertexWeight (p i) z)
      (fun i => measurable_depthVertexWeight (p i))

/-- Full product substitution, with both densities displayed relative
to product Lebesgue measure. -/
theorem product_radial_change_unweighted {B : Type*} [Fintype B]
    (p : B → ℝ) (F : (B → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Set.pi Set.univ (fun _ : B => Ioo (0 : ℝ) 1),
      (∏ i, ENNReal.ofReal ((r i) ^ (4 - p i))) *
        F (fun i => collarDepth (r i))) =
      ∫⁻ z in Set.pi Set.univ (fun _ : B => Ioi (0 : ℝ)),
        (∏ i, ENNReal.ofReal (depthVertexWeight (p i) (z i))) * F z := by
  have h := product_radial_change p F hF
  rw [radialPowerMeasure_pi, depthPowerMeasure_pi,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun r : B → ℝ => ∏ i, ENNReal.ofReal ((r i) ^ (4 - p i)))
      (g := fun r : B → ℝ => F (fun i => collarDepth (r i)))
      (Finset.measurable_prod _ fun _ _ => by fun_prop)
      (hF.comp (measurable_pi_lambda _ fun i =>
        measurable_collarDepth.comp (measurable_pi_apply i))),
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun z : B → ℝ => ∏ i, ENNReal.ofReal (depthVertexWeight (p i) (z i)))
      (g := F)
      (Finset.measurable_prod _ fun i _ =>
        ((measurable_depthVertexWeight (p i)).comp
          (measurable_pi_apply i)).ennreal_ofReal) hF] at h
  exact h

/-- Exact equality of the original scalar cyclic Green integral and
the depth-coordinate integral. Neither side is assumed finite. -/
theorem radialGreenWord_lintegral_eq_depthGreenWord {n : ℕ}
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    (∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
      ENNReal.ofReal (radialGreenWord p mode r)) =
      ∫⁻ z in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioi (0 : ℝ)),
        ENNReal.ofReal (depthGreenWord p mode z) := by
  let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun z =>
    ∏ i, ENNReal.ofReal (collarModeGreen (mode i) (z i) (z (i + 1)))
  have hF : Measurable F :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_collarModeGreen_coordinates (mode i) i (i + 1)).ennreal_ofReal
  calc
    _ = ∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
        (∏ i, ENNReal.ofReal ((r i) ^ (4 - p i))) *
          F (fun i => collarDepth (r i)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)] with r hr
      have hrpos (i) : 0 < r i := (hr i (mem_univ i)).1
      have hd (i) : 0 ≤ collarDepth (r i) :=
        (collarDepth_in_positive_halfline (hr i (mem_univ i))).le
      rw [radialGreenWord_factorization p mode r hrpos,
        ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
          rpow_nonneg (hrpos i).le _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => rpow_nonneg (hrpos i).le _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ =>
          collarModeGreen_nonnegative (mode i) (hd i) (hd (i + 1)))]
    _ = _ := product_radial_change_unweighted p F hF
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with z hz
      have hz0 (i) : 0 ≤ z i := (hz i (mem_univ i)).le
      have hw (i) : 0 ≤ depthVertexWeight (p i) (z i) :=
        rpow_nonneg (by linarith [hz0 i]) _
      rw [depthGreenWord, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hw i),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hw i),
        ENNReal.ofReal_prod_of_nonneg (fun i _ =>
          collarModeGreen_nonnegative (mode i) (hz0 i) (hz0 (i + 1)))]

end UV.ExpandedNormalWord

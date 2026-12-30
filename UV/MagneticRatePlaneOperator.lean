import UV.MagneticRatePlaneBands

/-! The two Cartesian integrals converge in operator norm before either normal endpoint is sewn. Their difference is the magnetic response operator for the same diffusivity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

variable (d : RadialRate) {t b : ℝ}

def free (t : ℝ) : NOp :=
  ∫ p, fibre (physical d) (square p.1 + square p.2) t ∂freeMeasure

def magnetic (b t : ℝ) : NOp :=
  ∫ p, fibre (physical d) (level b p.1 + square p.2) t ∂fieldMeasure b

theorem pulled {X : Type} [MeasurableSpace X] (μ : Measure X) {r : X → ℝ}
    (hr : Measurable r) {c : ℝ} (B : Band c) (he : μ.map r = spectral B) (ht : 0 < t) :
    Integrable (fun p => fibre (physical d) (r p) t) μ ∧
      (∫ p, fibre (physical d) (r p) t ∂μ) = bandHeat (physical d) B t := by
  have hi : Integrable (fun x => fibre (physical d) x t) (μ.map r) := by
    rw [he,spectral]
    exact Integrable.smul_measure (μ := B.μ) (f := fun x => fibre (physical d) x t)
      (ε := NOp) (c := ENNReal.ofReal B.scale)
      (fibre_integrable (physical d) B ht) ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable hr.aemeasurable).mp hi,?_⟩
  rw [←integral_map hr.aemeasurable hi.aestronglyMeasurable,he,spectral,
    integral_smul_measure,ENNReal.toReal_ofReal B.positive.le]
  rfl

theorem free_integrable (ht : 0 < t) :
    Integrable (fun p => fibre (physical d) (square p.1 + square p.2) t) freeMeasure ∧
    free d t = bandHeat (physical d) (horizontal 0) t :=
  pulled d freeMeasure freeRate_meas _ free_readout ht

theorem magnetic_integrable (hb : b ≠ 0) (ht : 0 < t) :
    Integrable (fun p => fibre (physical d) (level b p.1 + square p.2) t) (fieldMeasure b) ∧
    magnetic d b t = bandHeat (physical d) (horizontal b) t :=
  pulled d (fieldMeasure b) (fieldRate_meas b) _ (field_readout hb) ht

/-- At zero field both planes are continuous. -/
def response (b t : ℝ) : NOp :=
  if b = 0 then 0 else free d t - magnetic d b t

theorem identify (ht : 0 < t) (b : ℝ) :
    response d b t = lossOp (physical d) b t := by
  by_cases h : b = 0
  · subst b
    simp [response,lossOp]
  rw [response,if_neg h,(free_integrable d ht).2,(magnetic_integrable d h ht).2]
  rfl

end UV.HorizontalField.Cartesian

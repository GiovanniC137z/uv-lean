import UV.MagneticRatePlaneMeasure

/-! Cartesian momentum spaces before squaring the radii. In a field only the unquantized plane carries continuous momenta. Both signs of the field give the same spectral measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

def freeMeasure : Measure (Plane × Plane) := momentum.prod momentum
def freeRate (p : Plane × Plane) := square p.1 + square p.2
def fieldMeasure (b : ℝ) : Measure (ℕ × Plane) :=
  ENNReal.ofReal (|b|/(2*π)) • (Measure.count.prod momentum)
def fieldRate (b : ℝ) (p : ℕ × Plane) := level b p.1 + square p.2

def spectral {b : ℝ} (B : Band b) : Measure ℝ :=
  ENNReal.ofReal B.scale • B.μ

theorem freeRate_meas : Measurable freeRate :=
  (measurable_square.comp measurable_fst).add (measurable_square.comp measurable_snd)

theorem fieldRate_meas (b : ℝ) : Measurable (fieldRate b) :=
  ((measurable_of_countable (level b)).comp measurable_fst).add (measurable_square.comp measurable_snd)

theorem free_readout : freeMeasure.map freeRate = spectral (horizontal 0) := by
  let w := fun z : ℝ × ℝ => z.1 + z.2
  have hw : Measurable w := measurable_fst.add measurable_snd
  have he : horizontal 0 = freeBand := by simp [horizontal]
  rw [he]
  change Measure.map (w ∘ Prod.map square square) (momentum.prod momentum) =
    ENNReal.ofReal ((4*π)⁻¹^2) • Measure.map w (planeMeasure.prod planeMeasure)
  rw [←Measure.map_map hw (measurable_square.prodMap measurable_square),
    ←Measure.map_prod_map _ _ measurable_square measurable_square,pushforward,
    Measure.prod_smul_left,Measure.prod_smul_right,Measure.map_smul,Measure.map_smul,
    smul_smul,density,ENNReal.ofReal_pow (by positivity),sq]

theorem field_readout {b : ℝ} (hb : b ≠ 0) :
    (fieldMeasure b).map (fieldRate b) = spectral (horizontal b) := by
  let w := fun z : ℕ × ℝ => level b z.1 + z.2
  have hw : Measurable w :=
    ((measurable_of_countable (level b)).comp measurable_fst).add measurable_snd
  have he : horizontal b = fieldBand hb := by simp [horizontal,hb]
  rw [he,fieldMeasure,Measure.map_smul]
  change ENNReal.ofReal (|b|/(2*π)) •
    Measure.map (w ∘ Prod.map id square) ((Measure.count : Measure ℕ).prod momentum) =
    ENNReal.ofReal (|b|/(2*π)/(4*π)) • Measure.map w (Measure.count.prod planeMeasure)
  rw [←Measure.map_map hw (measurable_id.prodMap measurable_square),
    ←Measure.map_prod_map _ _ measurable_id measurable_square,Measure.map_id,pushforward,
    Measure.prod_smul_right,Measure.map_smul,smul_smul,density,
    ←ENNReal.ofReal_mul (by positivity),←div_eq_mul_inv]

end UV.HorizontalField.Cartesian

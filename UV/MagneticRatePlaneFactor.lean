import UV.MagneticRatePlaneWeight

/-! Removing the conserved label of a Landau level by integration. The other spectral coordinates have an arbitrary s-finite measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace P] {μ : Measure P} [SFinite μ] {b : ℝ} (x : ℝ)

def lifted (b x : ℝ) (N : P → ℕ) (F : P → E) (z : P × ℝ) :=
  weight b x (N z.1) z.2 • F z.1

omit [CompleteSpace E] in
theorem integrated_norm (hb : b ≠ 0) (n : ℕ) (A : E) :
    (∫ k, ‖weight b x n k • A‖) = |b| / (2 * π) * ‖A‖ := by
  simp only [norm_smul,Real.norm_of_nonneg (weight_nonneg x b n _),integral_mul_const,
    (integrate_weight x hb n).2]

theorem measurable_pair (w : ℕ → ℝ → ℝ) (hw : ∀ n, Continuous (w n))
    {N : P → ℕ} (hN : Measurable N) :
    Measurable (fun z : P × ℝ => w (N z.1) z.2) := by
  have hf : Measurable (fun z : ℝ × ℕ => w z.2 z.1) :=
    measurable_from_prod_countable_left (f := fun z : ℝ × ℕ => w z.2 z.1)
      (fun n => (hw n).measurable)
  exact hf.comp (measurable_snd.prodMk (hN.comp measurable_fst))

omit [SFinite μ] [CompleteSpace E] in
theorem integrable_joint (hb : b ≠ 0) {N : P → ℕ} (hN : Measurable N)
    {F : P → E} (hi : Integrable F μ) :
    Integrable (lifted b x N F) (μ.prod volume) := by
  have ha : AEStronglyMeasurable (lifted b x N F) (μ.prod volume) :=
    (measurable_pair (weight b x) (continuous_weight x b) hN).aestronglyMeasurable.smul
      (hi.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  refine (integrable_prod_iff ha).mpr ⟨ae_of_all _ (fun p =>
    (integrate_weight x hb (N p)).1.smul_const (F p)),?_⟩
  change Integrable (fun p : P => ∫ k, ‖weight b x (N p) k • F p‖) μ
  simp_rw [integrated_norm x hb]
  exact hi.norm.const_mul _

theorem joint_factor (hb : b ≠ 0) {N : P → ℕ} (hN : Measurable N) {F : P → E}
    (hi : Integrable F (ENNReal.ofReal (|b|/(2*π)) • μ)) :
    Integrable (lifted b x N F) (μ.prod volume) ∧
    (∫ z,lifted b x N F z ∂μ.prod volume) = ∫ p,F p ∂(ENNReal.ofReal (|b|/(2*π)) • μ) := by
  have hc : ENNReal.ofReal (|b|/(2*π)) ≠ 0 := by positivity
  have hi' := (integrable_smul_measure hc ENNReal.ofReal_ne_top).mp hi
  have hl := integrable_joint x hb hN hi'
  refine ⟨hl,?_⟩
  rw [integral_prod _ hl,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  simp only [lifted,integral_smul_const,(integrate_weight x hb _).2,integral_smul]

end UV.HorizontalField.Cartesian

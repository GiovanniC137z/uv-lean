import UV.WilsonFiniteGraphSpin

/-! The absolute momentum sum and removal of bounded Fourier cutoffs
for each source permutation, each finite list of open paths, and every
placement of internal and external marks. -/

noncomputable section
namespace UV.WilsonCharge

open Classical Finset Set MeasureTheory Filter UV.FurtherCurvatureShell
open scoped ContDiff ENNReal ComplexOrder Topology
namespace VisitGraph

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

abbrev Circulation (n t : ℕ) (s : Fin 4 → ℕ) :=
  (Fin n → TorusMode) × (Fin t → TorusMode) × ((j : Fin 4) → Fin (s j) → TorusMode)

def coefficientAt (u : ℝ → ℂ) (m w : ℝ) (a b : SpinLabel s r c)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (C : ℂ) (v : Circulation n t s) :=
  G.fullAmplitude u m w a b D C v.1 v.2.1 v.2.2

def graphSum (u : ℝ → ℂ) (m w : ℝ) (a b : SpinLabel s r c)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (C : ℂ) : ℝ≥0∞ :=
  ∑' v, ‖G.coefficientAt u m w a b D C v‖ₑ

theorem graph_budget {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2)
    (m w : ℝ) (a b : SpinLabel s r c) (C : ℂ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ p, p ≠ 0 → (D p).PosSemidef) → G.graphSum u m w a b D C ≤ K * (8 * wilsonPhotonBudget D)^n := by
  choose K hc bound using fun kin : VisitSlot s r c → Bool =>
    G.amplitude_budget hu hs (G.kineticCount kin) (C * G.spinConstant m w a b kin)
  refine ⟨∑ kin, K kin, ENNReal.sum_lt_top.mpr (fun kin _ => hc kin), ?_⟩
  intro D hD
  let term := fun kin (v : Circulation n t s) => G.amplitude u (G.kineticCount kin) D
    (C * G.spinConstant m w a b kin) v.1 v.2.1 v.2.2
  calc
    _ ≤ ∑' v : Circulation n t s, ∑ kin, ‖term kin v‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro v
      rw [coefficientAt, G.full_amplitude_expansion hu hs]
      exact enorm_sum_le _ _
    _ = ∑ kin, ∑' v, ‖term kin v‖ₑ := Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro kin _
      simpa only [term, ENNReal.tsum_prod', absoluteAmplitude] using bound kin D hD

theorem graph_summable {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2)
    (m w : ℝ) (a b : SpinLabel s r c) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (hD : ∀ p, p ≠ 0 → (D p).PosSemidef) (hb : wilsonPhotonBudget D < ⊤) (C : ℂ) :
    Summable (fun v => ‖G.coefficientAt u m w a b D C v‖) := by
  obtain ⟨K,hK,bound⟩ := G.graph_budget hu hs m w a b C
  have finite := (bound D hD).trans_lt (ENNReal.mul_lt_top hK (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by finiteness) hb)))
  simpa only [toReal_enorm] using ENNReal.summable_toReal (show G.graphSum u m w a b D C ≠ ⊤ from finite.ne)

/-- The cutoff can constrain any collection of the original charged and
photon Fourier indices, including their shifted momenta. -/
theorem remove_cutoff {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2)
    (m w : ℝ) (a b : SpinLabel s r c) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (hD : ∀ p, p ≠ 0 → (D p).PosSemidef) (hb : wilsonPhotonBudget D < ⊤) (C : ℂ)
    (cut : ℕ → Circulation n t s → ℂ) (B : ℝ) (bounded : ∀ N v, ‖cut N v‖ ≤ B)
    (exhaust : ∀ v, Tendsto (fun N => cut N v) atTop (𝓝 1)) :
    Tendsto (fun N => ∑' v, cut N v * G.coefficientAt u m w a b D C v) atTop
      (𝓝 (∑' v, G.coefficientAt u m w a b D C v)) := by
  apply tendsto_tsum_of_dominated_convergence ((G.graph_summable hu hs m w a b D hD hb C).mul_left B)
  · intro v
    simpa only [one_mul] using (exhaust v).mul_const (G.coefficientAt u m w a b D C v)
  · exact .of_forall fun N v => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bounded N v) (norm_nonneg _))

theorem integrated_graph_budget (μ : Measure ℝ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2)
    (m w : ℝ) (a b : SpinLabel s r c) (C : ℂ)
    (cost : (∫⁻ L in Ici (0 : ℝ), (wilsonVisitBudget L)^n ∂μ) < ⊤) :
    (∫⁻ L in Ici (0 : ℝ), G.graphSum u m w a b (wilsonVisitedMatrix L) C ∂μ) < ⊤ := by
  obtain ⟨K,hK,bound⟩ := G.graph_budget hu hs m w a b C
  have finite : K * (8 : ℝ≥0∞)^n < ⊤ := ENNReal.mul_lt_top hK (by finiteness)
  apply lt_of_le_of_lt (b := K * 8^n * ∫⁻ L in Ici (0 : ℝ), (wilsonVisitBudget L)^n ∂μ)
  · rw [← lintegral_const_mul' _ _ finite.ne]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
    simpa only [wilson_visited_matrix_budget, mul_pow, mul_assoc] using
      bound (wilsonVisitedMatrix L) (fun p _ => wilson_visited_matrix_positive hL p)
  · exact ENNReal.mul_lt_top finite cost

end VisitGraph
end UV.WilsonCharge

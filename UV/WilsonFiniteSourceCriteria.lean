import UV.WilsonFiniteDepthContact
import UV.WilsonFiniteSourceAverage
import UV.WilsonFiniteGraphModes
import UV.WilsonFiniteFourierWick

/-! The two directions of the Wilson sewing tests. The upper implications
quantify directly over the data of the finite source coefficient; the
lower implications evaluate explicit contacts in that same action. -/

noncomputable section
namespace UV.WilsonCharge

open Classical Set MeasureTheory Filter UV.FurtherCurvatureShell
open scoped ContDiff ENNReal ComplexOrder Topology

/-- Absolute norm sum of each spin entry of each permutation/open-path
coefficient, for any finite number of prescribed exterior Fourier marks. -/
def FiniteSourceOrder (u : ℝ → ℂ) (m w : ℝ) (n : ℕ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ {d x o : ℕ} {c : Fin o → ℕ} (S : SourceGraph d n x o c) (a b : SourceVisit d c → Fin 4) (C : ℂ),
    Summable (fun v => ‖S.diagram.coefficientAt u m w (a ∘ S.layout) (b ∘ S.layout) D C v‖)

/-- The averaged coefficients use one common depth for every internal
line. A fixed bounded external transfer may depend on that same depth. -/
def AveragedSourceOrder (u : ℝ → ℂ) (m w : ℝ) (n : ℕ) (μ : Measure ℝ) : Prop :=
  ∀ {d x o : ℕ} {c : Fin o → ℕ} (S : SourceGraph d n x o c) (a b : SourceVisit d c → Fin 4) (C : ℂ)
    (weight : ℝ → ℂ) (B : ℝ), AEMeasurable weight (μ.restrict (Ici 0)) → (∀ L, 0 ≤ L → ‖weight L‖ ≤ B) →
    Summable (fun v => ‖∫ L in Ici (0 : ℝ), weight L *
      S.diagram.coefficientAt u m w (a ∘ S.layout) (b ∘ S.layout) (wilsonVisitedMatrix L) C v ∂μ‖)

theorem source_order_of_budget {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2)
    (m w : ℝ) (n : ℕ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (hD : ∀ p, p ≠ 0 → (D p).PosSemidef) (hb : wilsonPhotonBudget D < ⊤) : FiniteSourceOrder u m w n D := by
  intro d x o c S a b C
  exact S.diagram.graph_summable hu hs m w (a ∘ S.layout) (b ∘ S.layout) D hD hb C

theorem averaged_source_of_cost {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2)
    (m w : ℝ) (n : ℕ) (μ : Measure ℝ) (cost : (∫⁻ L in Ici (0 : ℝ), (wilsonVisitBudget L)^n ∂μ) < ⊤) :
    AveragedSourceOrder u m w n μ := by
  intro d x o c S a b C weight B mw bd
  exact (S.diagram.averaged_coefficients μ hu hs m w (a ∘ S.layout) (b ∘ S.layout) C weight B mw bd cost).2

/-- Every source graph is absolutely summable when B(D) is finite. When
B(D) diverges the vacuum graph at order ge² already has an infinite
contracted trace, after its proper-time and physical length integrations. -/
theorem source_photon_criterion {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1 : ℝ) 2) (pos : ∀ h,0 ≤ u h) (mass : 0 < ∫ h,u h)
    (m w : ℝ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (hD : ∀ p, p ≠ 0 → (D p).PosSemidef) :
    (wilsonPhotonBudget D < ⊤ → ∀ n, FiniteSourceOrder (fun h => (u h : ℂ)) m w n D) ∧
    ((∑' t : Fin 4 × TorusMode, wilsonPhotonDiagonal D t.1 t.2 *
      ENNReal.ofReal (∫ h, u h * (twoMarkTrace t.1 t.2 h).re)) < ⊤ ↔ wilsonPhotonBudget D < ⊤) := by
  obtain ⟨hi,out,hsc⟩ := WilsonCharacterRouting.smooth_length_density hu hs
  exact ⟨fun hb n => source_order_of_budget (Complex.ofRealCLM.contDiff.comp hu) hsc m w n D hD hb,
    two_mark_exact_test hi pos out mass D⟩

/-- Sufficiency for every finite visit order, and necessity on a single
visit with exactly n internal pairs and an opposite pair of external
probes. Both use the identical preparation and common-duration measure. -/
theorem source_depth_criterion (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2) (pos : ∀ h,0 ≤ u h) (mass : 0 < ∫ h,u h)
    (m w : ℝ) {n : ℕ} (hn : 0 < n) (j : Fin 4) {ext : TorusMode} (perp : ext j = 0) :
    let criterion := μ {0} = 0 ∧ (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal (L^(-(n : ℝ)/2)) ∂μ) < ⊤
    (criterion → AveragedSourceOrder (fun h => (u h : ℂ)) m w n μ) ∧
    ((∫⁻ L in Ici (0 : ℝ), ENNReal.ofReal ((wilsonBoundaryTransfer L (‖wilsonIntegerMomentum ext‖^2))^2) *
      repeatedContact u n L j ext ∂μ) < ⊤ ↔ criterion) := by
  obtain ⟨hi,out,hsc⟩ := WilsonCharacterRouting.smooth_length_density hu hs
  exact ⟨fun hc => averaged_source_of_cost (Complex.ofRealCLM.contDiff.comp hu) hsc m w n μ
    ((wilson_budget_depth_iff μ hn).mpr hc), depth_contact_exact_test μ hi pos out mass hn j perp⟩

end UV.WilsonCharge

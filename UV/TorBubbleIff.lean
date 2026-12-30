import UV.TorBubbleAtom
import UV.TorBubbleRouteUpper
import UV.TorBubbleCutoff

/-! The sharp requirement on the common depth law for the chain of
n transverse bubbles. The determinant has 2n photon insertions here. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped ENNReal
namespace UV.SoftMass.Torus

theorem sufficient {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    {m : ℝ} (hm : 0<m) (e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ)
    (h0 : μ {0} = 0)
    (hi : (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(2*n))⁻¹ ∂μ) < ⊤) :
    graphCost μ m e Q i n < ⊤ := by
  let W := ENNReal.ofReal (constCost m e Q n)
  let f := fun L : ℝ => ENNReal.ofReal (L^(2*n))⁻¹
  have hb : (∫⁻ L, W + W*(Ioc (0:ℝ) 1).indicator f L ∂μ) < ⊤ := by
    rw [lintegral_add_left measurable_const,lintegral_const,
      lintegral_const_mul' W _ ENNReal.ofReal_ne_top,lintegral_indicator measurableSet_Ioc]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi⟩
  have ha : ∀ᵐ L ∂μ, L ≠ (0:ℝ) := by simpa [ae_iff] using h0
  rw [graph_cost_eq hμ]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_mono_ae ?_) hb)
  filter_upwards [hμ,ha] with L hL hne
  have hp := lt_of_le_of_ne hL (Ne.symm hne)
  rcases le_total L 1 with h|h
  · refine le_add_left ?_
    rw [indicator_of_mem (show L ∈ Ioc (0:ℝ) 1 from ⟨hp,h⟩)]
    exact route_upper hm hp le_rfl h e Q i n
  refine le_add_right ?_
  simpa only [one_pow,inv_one,ENNReal.ofReal_one,mul_one] using
    (route_upper hm zero_lt_one h le_rfl e Q i n)

/-- Quantifies over finite positive laws supported on the nonnegative
half-line. The exact criterion applies to every positive chain order. -/
theorem common_depth_iff {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    {m e : ℝ} (hm : 0<m) (he : e≠0) {Q : DiracMomentum} (hq : Q≠0)
    (i : Polar Q) {n : ℕ} (hn : 0<n) :
    graphCost μ m e Q i n < ⊤ ↔ μ {0} = 0 ∧
      (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(2*n))⁻¹ ∂μ) < ⊤ :=
  ⟨fun h => ⟨order_no_atom hμ hm he hq hn h,forced_moment hμ hm he hq h⟩,
    fun h => sufficient hμ hm e Q i n h.1 h.2⟩

theorem all_chains_iff {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    {m e : ℝ} (hm : 0<m) (he : e≠0) {Q : DiracMomentum} (hq : Q≠0)
    (i : Polar Q) :
    (∀ n : ℕ, 0<n → graphCost μ m e Q i n < ⊤) ↔ μ {0}=0 ∧ ∀ s : ℝ,
      (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-s)) ∂μ) < ⊤ := by
  refine ⟨necessary_all hμ hm he hq,fun h n _ => sufficient hμ hm e Q i n h.1 ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (h.2 (↑(2*n)))
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with L hL
  rw [rpow_neg hL.1.le,rpow_natCast]

end UV.SoftMass.Torus

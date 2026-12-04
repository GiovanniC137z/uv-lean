import UV.WilsonFiniteGraphHistory

/-! Absolute summation of the contracted Wilson graph. The four shared
history integrals precede the norm. The bound is uniform in the photon
covariance and therefore also applies under a common depth law. -/

noncomputable section
namespace UV.WilsonCharge.VisitGraph

open Classical Finset Set MeasureTheory UV.FurtherCurvatureShell
open scoped ContDiff ENNReal ComplexOrder

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

def bareEdge (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin n → TorusMode) (i : Fin n) : ℂ :=
  if p i = 0 then 0 else D (p i) (G.axis (G.incoming i)) (G.axis (G.outgoing i))

/-- External wave numbers are prescribed, so their endpoint coefficients
are independent of all photon and charged circulations. -/
def externalCoefficient (e : Mark n x → Bool) : ℂ :=
  ∏ i : Fin x, G.coefficient e 0 (.inr (.inr i))

def amplitude (u : ℝ → ℂ) (b : Fin 4 → ℕ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (C : ℂ) (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) : ℂ :=
  if G.Conserved p then C * (∏ v : VisitSlot s r c, (wilsonChargedFactor (G.rowMode p k l v) : ℂ)) *
    (∫ h, G.historyIntegrand u b p k l h ∂Measure.pi (fun _ : Fin 4 => volume)) * ∏ i, G.bareEdge D p i
  else 0

private theorem split_coefficients (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin n → TorusMode)
    (e : Mark n x → Bool) :
    (∏ a, G.coefficient e p a) * (∏ i, G.bareEdge D p i) = G.externalCoefficient e * ∏ i, G.edge D e p i := by
  have split (i : Fin n) : G.edge D e p i = G.coefficient e p (.inl i) *
      G.coefficient e p (.inr (.inl i)) * G.bareEdge D p i := by
    by_cases q : p i = 0 <;> simp [edge, bareEdge, coefficient, owner, q, mul_comm, mul_left_comm, mul_assoc]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [split, prod_mul_distrib, externalCoefficient]
  change _ = (∏ i : Fin x, G.coefficient e p (.inr (.inr i))) * _
  ac_rfl

theorem amplitude_expansion {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1 : ℝ) 2) (b : Fin 4 → ℕ)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (C : ℂ)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode) :
    G.amplitude u b D C p k l =
      ∑ e : Mark n x → Bool, G.signedEndpoint u b D e (C * G.externalCoefficient e) p k l := by
  by_cases hc : G.Conserved p
  · simp only [amplitude, signedEndpoint, if_pos hc, G.history_integral u hu hs, mul_sum, sum_mul]
    apply sum_congr rfl
    intro e _
    linear_combination C * (∏ v, (wilsonChargedFactor (G.rowMode p k l v) : ℂ)) *
      (∏ j, G.lengthIntegral u b e p k l j) * G.split_coefficients D p e
  · simp [amplitude, signedEndpoint, hc]

def absoluteAmplitude (u : ℝ → ℂ) (b : Fin 4 → ℕ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (C : ℂ) : ℝ≥0∞ := ∑' p, ∑' k, ∑' l, ‖G.amplitude u b D C p k l‖ₑ

theorem absolute_amplitude_le {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1 : ℝ) 2) (b : Fin 4 → ℕ)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (C : ℂ) :
    G.absoluteAmplitude u b D C ≤ ∑ e : Mark n x → Bool,
      ‖C * G.externalCoefficient e‖ₑ * (G.route e).absoluteSum u b D := by
  let f := fun e p k l => ‖G.signedEndpoint u b D e (C * G.externalCoefficient e) p k l‖ₑ
  calc
    _ ≤ ∑' p, ∑' k, ∑' l, ∑ e, f e p k l := by
      apply ENNReal.tsum_le_tsum
      intro p
      apply ENNReal.tsum_le_tsum
      intro k
      apply ENNReal.tsum_le_tsum
      intro l
      rw [G.amplitude_expansion hu hs]
      exact enorm_sum_le _ _
    _ = ∑ e, ∑' p, ∑' k, ∑' l, f e p k l := by
      simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ = _ := sum_congr rfl fun e _ => G.endpoint_sum u b D e (C * G.externalCoefficient e)

/-- One finite constant for the actual common-length-integrated graph,
including any fixed spin and combinatorial coefficient, at every covariance. -/
theorem amplitude_budget {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1 : ℝ) 2) (b : Fin 4 → ℕ) (C : ℂ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ p, p ≠ 0 → (D p).PosSemidef) →
        G.absoluteAmplitude u b D C ≤ K * (8 * wilsonPhotonBudget D) ^ n := by
  choose K hK bound using fun e : Mark n x → Bool => (G.route e).joint_budget hu hs b
  refine ⟨∑ e, ‖C * G.externalCoefficient e‖ₑ * K e, ENNReal.sum_lt_top.mpr
    (fun e _ => ENNReal.mul_lt_top (by finiteness) (hK e)), ?_⟩
  intro D hD
  apply (G.absolute_amplitude_le hu hs b D C).trans
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  rw [mul_assoc]
  exact mul_le_mul_left' (bound e D hD) _

theorem common_depth_finite (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2)
    (b : Fin 4 → ℕ) (C : ℂ) (hn : 0 < n) (h₀ : μ {0} = 0)
    (hm : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal (L ^ (-(n : ℝ)/2)) ∂μ) < ⊤) :
    (∫⁻ L in Ici (0 : ℝ), G.absoluteAmplitude u b (wilsonVisitedMatrix L) C ∂μ) < ⊤ := by
  obtain ⟨K,hK,bound⟩ := G.amplitude_budget hu hs b C
  have finite : K * (8 : ℝ≥0∞)^n < ⊤ := ENNReal.mul_lt_top hK (by finiteness)
  apply lt_of_le_of_lt (b := K*8^n*∫⁻ L in Ici (0 : ℝ), (wilsonVisitBudget L)^n ∂μ)
  · rw [← lintegral_const_mul' _ _ finite.ne]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
    simpa only [wilson_visited_matrix_budget, mul_pow, mul_assoc] using
      bound (wilsonVisitedMatrix L) (fun p _ => wilson_visited_matrix_positive hL p)
  · exact ENNReal.mul_lt_top finite ((wilson_budget_depth_iff μ hn).mpr ⟨h₀,hm⟩)

end UV.WilsonCharge.VisitGraph

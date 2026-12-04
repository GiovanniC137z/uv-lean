import UV.WilsonFiniteGraphBudget

/-! The common four-length integral of an oriented graph, before expanding any
endpoint numerator. Internal and external marks use the same incidence map. -/

noncomputable section
namespace UV.WilsonCharge.VisitGraph

open Classical Finset Set MeasureTheory UV.FurtherCurvatureShell
open scoped ContDiff ENNReal

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

def coefficient (e : Mark n x → Bool) (p : Fin n → TorusMode) (a : Mark n x) : ℂ :=
  wilsonMarkCoefficient (G.axial p a) (G.direction (G.owner a)) (e a)

def axisWindow (u : ℝ → ℂ) (b : Fin 4 → ℕ) (e : Mark n x → Bool)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (j : Fin 4) (h : ℝ) : ℂ :=
  wilsonMarkCharacter (G.phaseAt p k l j + G.endFrequency e p j) h *
    (u h * (h : ℂ) ^ (G.zeroPower p j).val / (h : ℂ) ^ b j)

def historyIntegrand (u : ℝ → ℂ) (b : Fin 4 → ℕ)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (h : Fin 4 → ℝ) : ℂ :=
  (∏ j, u (h j) / (h j : ℂ) ^ b j * wilsonMarkCharacter (G.phaseAt p k l j) (h j)) *
    ∏ a, wilsonSegmentMark (G.axial p a)
      ((wilsonHopSign (G.direction (G.owner a)) : ℝ) * h (G.axis (G.owner a)))

private theorem group_mark (f : Mark n x → ℂ) :
    (∏ j, ∏ a ∈ G.sameAxis j, f a) = ∏ a, f a :=
  Finset.prod_fiberwise univ (fun a => G.axis (G.owner a)) f

private theorem window_product (u : ℝ → ℂ) (b : Fin 4 → ℕ) (e : Mark n x → Bool)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (h : Fin 4 → ℝ) :
    (∏ j, u (h j) / (h j : ℂ) ^ b j * wilsonMarkCharacter (G.phaseAt p k l j) (h j)) *
    (∏ a, (h (G.axis (G.owner a)) : ℂ) ^ (if G.axial p a = 0 then 1 else 0 : ℕ) *
      wilsonMarkCharacter (wilsonMarkFrequency (G.axial p a) (G.direction (G.owner a)) (e a))
        (h (G.axis (G.owner a)))) = ∏ j, G.axisWindow u b e p k l j (h j) := by
  rw [← G.group_mark, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  let A := G.sameAxis j
  let F := fun a => wilsonMarkFrequency (G.axial p a) (G.direction (G.owner a)) (e a)
  have fixAxis : (∏ a ∈ A, (h (G.axis (G.owner a)) : ℂ) ^ (if G.axial p a = 0 then 1 else 0 : ℕ) *
      wilsonMarkCharacter (F a) (h (G.axis (G.owner a)))) =
      ∏ a ∈ A, (h j : ℂ) ^ (if G.axial p a = 0 then 1 else 0 : ℕ) * wilsonMarkCharacter (F a) (h j) := by
    apply prod_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  have char : (∏ a ∈ A, wilsonMarkCharacter (F a) (h j)) = wilsonMarkCharacter (∑ a ∈ A, F a) (h j) := by
    simp only [wilsonMarkCharacter, Int.cast_sum, Finset.sum_mul, Complex.exp_sum]
  rw [fixAxis, prod_mul_distrib, prod_pow_eq_pow_sum, char]
  simp only [axisWindow, wilson_mark_character_add, zeroPower, endFrequency, Finset.sum_boole, Nat.cast_id, A, F]
  ring

theorem history_integrand_expansion (u : ℝ → ℂ) (b : Fin 4 → ℕ)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (h : Fin 4 → ℝ) :
    G.historyIntegrand u b p k l h = ∑ e : Mark n x → Bool,
      (∏ a, G.coefficient e p a) * ∏ j, G.axisWindow u b e p k l j (h j) := by
  unfold historyIntegrand
  simp_rw [wilson_segment_characters]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← G.window_product u b e p k l h]
  simp only [coefficient, prod_mul_distrib]
  ring

/-- Exact endpoint expansion after integration on the shared history. -/
theorem history_integral (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1 : ℝ) 2) (b : Fin 4 → ℕ)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) :
    (∫ h, G.historyIntegrand u b p k l h ∂Measure.pi (fun _ : Fin 4 => volume)) =
      ∑ e : Mark n x → Bool, (∏ a, G.coefficient e p a) * ∏ j, G.lengthIntegral u b e p k l j := by
  have hi (e : Mark n x → Bool) (j : Fin 4) : Integrable (G.axisWindow u b e p k l j) := by
    obtain ⟨hc,hd⟩ := wilson_length_window hu hs (G.zeroPower p j).val (b j)
    apply (hd.continuous.integrable_of_hasCompactSupport hc).bdd_mul
    · apply Continuous.aestronglyMeasurable
      unfold wilsonMarkCharacter
      fun_prop
    · refine ⟨1, fun z => ?_⟩
      simpa only [wilsonMarkCharacter, Complex.ofReal_mul, Complex.ofReal_intCast] using
        (Complex.norm_exp_ofReal_mul_I ((G.phaseAt p k l j + G.endFrequency e p j : ℤ) * z)).le
  simp_rw [G.history_integrand_expansion u b]
  rw [integral_finset_sum _ (fun e _ => (Integrable.fintype_prod (hi e)).const_mul _)]
  apply sum_congr rfl
  intro e _
  rw [integral_const_mul, integral_fintype_prod_eq_prod (G.axisWindow u b e p k l)]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [lengthIntegral, axisWindow, wilsonMarkCharacter, wilsonLengthCharacter,
    Complex.ofReal_mul, Complex.ofReal_intCast]

end UV.WilsonCharge.VisitGraph

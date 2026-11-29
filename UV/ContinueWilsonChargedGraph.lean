import UV.ContinueWilsonMarkCharacters
import UV.FurtherCurvatureShell

/-! Joint absolute bound on a routed Wilson graph term after its four
shared length integrals. One-visit traces in a direction share their
window. Longer charged traces and photons retain independent loop momenta. -/

noncomputable section
open Real Finset
open UV.FurtherCurvatureShell (TorusMode)
open scoped ENNReal MatrixOrder ComplexOrder
namespace UV

/-- A Wick pair after the numerator of each directed segment mark has
been expanded in its two endpoint characters. The harmonic photon is removed. -/
def wilsonPhotonCharacter (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (p : TorusMode)
    (i j : Fin 4) (σ τ c d : Bool) : ℝ≥0∞ :=
  if p=0 then 0 else ENNReal.ofReal ‖wilsonMarkCoefficient (p i) σ c * D p i j *
    wilsonMarkCoefficient (-(p j)) τ d‖

theorem wilson_photon_character_budget {D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ}
    (hD : ∀ p, p≠0 → (D p).PosSemidef) (n : ℕ) (i j : Fin n → Fin 4)
    (σ τ c d : Fin n → Bool) :
    (∑' p : Fin n → TorusMode, ∏ k, wilsonPhotonCharacter D (p k) (i k) (j k) (σ k) (τ k) (c k) (d k)) ≤
      (8*wilsonPhotonBudget D)^n := by
  have bound (p : TorusMode) (a : Fin 4) (k : ℤ) (s v : Bool) (h : (k:ℝ)^2=(p a:ℝ)^2) :
      ‖wilsonMarkCoefficient k s v‖^2 ≤ 8/(1+(p a:ℝ)^2) := by
    apply (wilson_mark_coefficient_bound k s v).trans
    rw [h]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  apply le_trans (ENNReal.tsum_le_tsum fun p => prod_le_prod' fun k _ =>
    wilson_mixed_coefficient_bound hD (p k) (i k) (j k)
      (bound _ _ _ (σ k) (c k) rfl) (bound _ _ _ (τ k) (d k) (by rw [Int.cast_neg,neg_sq])))
  rw [wilson_joint_visit_sum (fun p : TorusMode => 8*∑ j, wilsonPhotonAxisWeight D p j) n,ENNReal.tsum_mul_left]
  exact le_rfl

/-- All one-visit loops of all four axes, plus any number of longer
closed lines. For each longer trace its running offsets are arbitrary.
The axial offsets can depend on every longer-loop momentum. -/
theorem wilson_all_charged_graph_bound (t : ℕ) (r : Fin 4 → ℕ) (extra : Fin t → ℕ)
    (W : Fin 4 → ℤ → ℝ≥0∞) (hW : ∀ j, (∑' q,W j q)<∞) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∀
      (σ : (j : Fin 4) → Fin (r j) → Bool)
      (q : (Fin t → TorusMode) → Fin 4 → ℤ)
      (a b : Fin t → TorusMode) (v : (i : Fin t) → Fin (extra i) → TorusMode),
      (∑' k : Fin t → TorusMode,
        (∏ i, ENNReal.ofReal (wilsonChargedFactor (k i+a i)*wilsonChargedFactor (k i+b i)*
          ∏ l, wilsonChargedFactor (k i+v i l))) *
        ∑' l : (j : Fin 4) → Fin (r j) → TorusMode,
          ∏ j, W j ((∑ i, if σ j i then l j i j else -(l j i j))+q k j) *
            ∏ i, ENNReal.ofReal (wilsonChargedFactor (l j i))) ≤ C := by
  choose A hA ha using fun j => wilson_shared_charged_uniform (r j) j (W j) (hW j)
  let B := (ENNReal.ofReal wilsonAxisSum)^4
  refine ⟨B^t * ∏ j, A j,ENNReal.mul_lt_top (by dsimp [B]; finiteness)
    (ENNReal.prod_lt_top fun j _ => hA j),fun σ q a b v => ?_⟩
  let f (i : Fin t) (k : TorusMode) := ENNReal.ofReal (wilsonChargedFactor (k+a i) * wilsonChargedFactor (k+b i) *
    ∏ l, wilsonChargedFactor (k+v i l))
  let g (k : Fin t → TorusMode) (j : Fin 4) (l : Fin (r j) → TorusMode) :=
    W j ((∑ i, if σ j i then l i j else -(l i j))+q k j) * ∏ i, ENNReal.ofReal (wilsonChargedFactor (l i))
  change (∑' k, (∏ i,f i (k i))*∑' l : (j : Fin 4) → Fin (r j) → TorusMode, ∏ j,g k j (l j)) ≤ _
  calc
    _ ≤ ∑' k : Fin t → TorusMode, (∏ i, f i (k i)) * ∏ j,A j := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [wilson_independent_sums (g k)]
      exact mul_le_mul_left' (prod_le_prod' (fun j _ => ha j (σ j) (q k j))) _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right,wilson_independent_sums f]
      apply mul_le_mul_right'
      calc
        _ ≤ ∏ _ : Fin t, B := prod_le_prod' fun i _ => wilson_charged_many_visit_bound (a i) (b i) (v i)
        _ = _ := by simp

/-- Summing a complete joint charged coefficient against all Wick momenta
only uses its uniform charged bound; momentum constraints and bounded open
propagators can be included in the charged coefficient. -/
theorem wilson_joint_character_graph {D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ}
    (hD : ∀ p, p≠0 → (D p).PosSemidef) {n : ℕ} (i j : Fin n → Fin 4)
    (σ τ c d : Fin n → Bool) (R : (Fin n → TorusMode) → ℝ≥0∞) {C : ℝ≥0∞} (hR : ∀ p,R p ≤ C) :
    (∑' p : Fin n → TorusMode, R p * ∏ k, wilsonPhotonCharacter D (p k) (i k) (j k) (σ k) (τ k) (c k) (d k)) ≤
      C*(8*wilsonPhotonBudget D)^n := by
  apply le_trans (ENNReal.tsum_le_tsum fun p => mul_le_mul_right' (hR p) _)
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_left' (wilson_photon_character_budget hD n i j σ τ c d) _

end UV

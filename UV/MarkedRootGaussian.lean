import UV.MarkedRootScale
import UV.MarkedRootSampling

/-! Sharp translated Gaussian lattice bound for an arbitrary finite
word, polynomial vertex order and closed simplex of time fractions. -/
noncomputable section
open Real
namespace UV.MarkedRoot
universe v

theorem charged_gaussian_sum (b : NormalReciprocalBasis) (a : OSFourSpace) (u : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type v} [Fintype ι] (w : ι → ℝ),
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∀ (c : ι → OSFourSpace) {t δ P : ℝ},
      0 < t → 0 ≤ δ → 0 ≤ P → (∀ i, ‖c i‖ ≤ P) →
      (∀ k : NormalReciprocalLattice b, ∀ i, δ ≤ ‖(k:OSFourSpace)+a+c i‖) →
      let term := fun k : NormalReciprocalLattice b =>
        (1+P+‖(k:OSFourSpace)‖)^u * exp (-t * wordEnergy w c a k)
      Summable term ∧ (∑' k, term k) ≤
        C*(1+P)^u * exp (-δ^2*t/2) * (1+t^(-2:ℝ)) * (1+t^(-(u:ℝ)/2)) := by
  obtain ⟨B,hB,e⟩ := lattice_statistics b
  have p := price_pos u a
  refine ⟨price u a * (B+1),by positivity,?_⟩
  intro ι inst w hw h1 c t δ P ht hd hp hc hg term
  let σ := min 1 (√t)
  obtain ⟨hs,h1s,hts,h4,hu⟩ := sizes ht u
  let d := center w c
  let A := price u a * (1+P)^u * exp (-δ^2*t/2)
  have hA : 0 ≤ A := by unfold A; positivity
  let q := fun k : NormalReciprocalLattice b => normalPacketWeight (σ • ((k:OSFourSpace)+(a+d)))
  have hq := e σ hs h1s (a+d)
  have h (k : NormalReciprocalLattice b) : term k ≤ A*(σ^u)⁻¹*q k :=
    one_center hs h1s ht hts hp a k d (center_le hw h1 c hc)
      (center_sq hw h1 c a k) (word_gap hw h1 c a k hd (hg k)) u
  have hh := hq.1.mul_left (A*(σ^u)⁻¹)
  have hi : Summable term := Summable.of_nonneg_of_le (fun k => by unfold term; positivity) h hh
  refine ⟨hi,(hi.tsum_le_tsum h hh).trans ?_⟩
  have bσ : 0 < σ := hs
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hq.2 (by positivity : 0 ≤ A*(σ^u)⁻¹)).trans ?_
  have hq4 : 0 ≤ (σ^4)⁻¹ := by positivity
  have hqt : 0 ≤ 1+t^(-(u:ℝ)/2) := by positivity
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hA)
    (mul_le_mul (le_add_of_nonneg_right zero_le_one : B ≤ B+1) h4 hq4 (by positivity))
    (mul_nonneg hB hq4) (mul_nonneg hA hqt)) ?_
  unfold A
  exact le_of_eq (by ring)

end UV.MarkedRoot

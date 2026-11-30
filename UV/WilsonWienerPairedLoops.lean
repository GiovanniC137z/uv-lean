import UV.WilsonWienerMarkedVertex
import UV.WilsonWienerPhotonEdges
import UV.WilsonWienerVacuumLoops

/-! Arbitrarily many Wick-paired photon marks and leading one-vertex
charged loops on one shared preparation. The photon harmonic is omitted. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator ComplexOrder

def pairedPorts {n : ℕ} (L : ℝ → ℝ) (i j : Fin n → Fin 4) (s t : Fin n → Bool)
    (p : Fin n → Frequency) (x : LengthTorus) : DiracMatrix :=
  (∏ a, axisMark L (i a) (s a) (p a (i a)) x * axisMark L (j a) (t a) (-(p a (j a))) x) • 1

private theorem paired_budget {L : ℝ → ℝ} {C : ℝ}
    (mark : ∀ j s n, Represents (C*markScale n) (fun x => axisMark L j s n x • (1:DiracMatrix)))
    {n : ℕ} (i j : Fin n → Fin 4) (s t : Fin n → Bool) (p : Fin n → Frequency) :
    Represents ((C*C)^n*∏ a,markScale (p a (i a))*markScale (p a (j a))) (pairedPorts L i j s t p) := by
  let f := fun a x => axisMark L (i a) (s a) (p a (i a)) x * axisMark L (j a) (t a) (-(p a (j a))) x
  have h (a) : Represents ((C*C)*(markScale (p a (i a))*markScale (p a (j a)))) (fun x => f a x • (1:DiracMatrix)) := by
    convert (mark (i a) (s a) (p a (i a))).product (mark (j a) (t a) (-(p a (j a)))) using 1
    · rw [markScale_neg]; ring
    · funext x; simp only [f,smul_mul_smul,one_mul]
  simpa only [mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using scalar_word f _ h

/-- The positive sum of the norms of the shared length integrals with
fixed pair endpoints, including any momentum-conservation restriction. -/
def leadingSum {n : ℕ} (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (r : Fin 4 → ℕ)
    (ports other : Fin n → Fin 4)
    (G : (Fin n → Frequency) → Symbol)
    (σ : (j : Fin 4) → Fin (r j) → Bool) (q : (Fin n → Frequency) → Frequency)
    (keep : (Fin n → Frequency) → ((j : Fin 4) → Fin (r j) → Frequency) → Bool)
    (D : Frequency → Matrix (Fin 4) (Fin 4) ℂ) : ℝ≥0∞ :=
  ∑' p : Fin n → Frequency, (∏ a,photonEntry D (ports a) (other a) (p a)) *
    ∑' k : (j : Fin 4) → Fin (r j) → Frequency, if keep p k then
      ENNReal.ofReal ‖mFourierCoeff (fun x => realSpin (preparedVacuum m w ρ x)*G p x)
        (fun j => signedFrequency j (σ j) (k j) (q p j))‖ *
      ∏ j,∏ a,ENNReal.ofReal ((wilsonPrincipal m w (k j a))⁻¹) else 0

/-- The joint absolute sum of the principal parts of any number of
single-visit loops with fixed paired ports is integrable in the original
common depth law at every positive marking depth. -/
theorem paired_leading_finite {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (hs : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2) (r : Fin 4 → ℕ) :
    ∃ L : ℝ → ℝ, (∀ h∈Icc (1:ℝ) 2,L (cos h)=h) ∧
      ∀ {n : ℕ} (i j : Fin n → Fin 4) (s t : Fin n → Bool) (σ : (j : Fin 4) → Fin (r j) → Bool)
        (q : (Fin n → Frequency) → Frequency) (keep : (Fin n → Frequency) → ((j : Fin 4) → Fin (r j) → Frequency) → Bool),
        (∫⁻ H in Ioi (0:ℝ), leadingSum m w ρ r i j
          (pairedPorts L i j s t) σ q keep (wilsonVisitedMatrix H) ∂wilsonNormalReturnMeasure d) < ⊤ := by
  obtain ⟨L,C,_,win,hC,marks⟩ := segment_budget
  obtain ⟨A,hA,loops⟩ := prepared_leading_loops hm hw r ρ sm hs
  refine ⟨L,win,fun {n} i j s t σ q keep => ?_⟩
  let B := (C*C)^n
  let K := A*ENNReal.ofReal B
  have hb : 0≤B := pow_nonneg (mul_self_nonneg _) _
  have hk : K<⊤ := ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top
  apply wilson_derived_graph_depth hd n _ hk
  intro H pos
  let D := wilsonVisitedMatrix H
  let P := fun p : Fin n → Frequency => ∏ a,markScale (p a (i a))*markScale (p a (j a))
  let E := fun p : Fin n → Frequency => ∏ a,photonEntry D (i a) (j a) (p a)
  have outer (p : Fin n → Frequency) :
      (∑' k : (j : Fin 4) → Fin (r j) → Frequency, if keep p k then
        ENNReal.ofReal ‖mFourierCoeff (fun x => realSpin (preparedVacuum m w ρ x)*pairedPorts L i j s t p x)
          (fun j => signedFrequency j (σ j) (k j) (q p j))‖ *
        ∏ j,∏ a,ENNReal.ofReal ((wilsonPrincipal m w (k j a))⁻¹) else 0) ≤ K*ENNReal.ofReal (P p) := by
    have bound := loops (B*P p) _ (paired_budget marks i j s t p) σ (q p)
    apply le_trans _ (bound.trans_eq (by rw [ENNReal.ofReal_mul hb,mul_assoc]))
    apply ENNReal.tsum_le_tsum; intro k; split <;> simp
  calc
    _ ≤ ∑' p, K*(E p*ENNReal.ofReal (P p)) := by
      apply ENNReal.tsum_le_tsum; intro p
      exact (mul_le_mul_left' (outer p) (E p)).trans_eq (by ac_rfl)
    _ ≤ K*(8*wilsonPhotonBudget D)^n := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_left' (photon_edge_sum (fun v _ => wilson_visited_matrix_positive pos.le v) i j) _

end UV.WilsonWiener

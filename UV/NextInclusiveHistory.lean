import UV.NextInclusiveBox

/-! Arc i in Lean has endpoint K_(i+1), with X i its squared norm. -/
noncomputable section
namespace UV.Inclusive
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

def clock {h : ℕ} (t : Fin h → ℝ) (i : ℕ) := if hi : i<h then t ⟨i,hi⟩ else 0

/-- Data for a reflected history in the spectral representation of the generator.
The first moment is the form energy in each undelayed prefix. -/
structure History (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  A : ℝ → E →ₗ[ℂ] E
  W : ℕ → E →ₗ[ℂ] E
  v : ℕ → E
  X : ℕ → ℝ
  L : ℝ
  C : ℝ
  hX : ∀ i, 0 ≤ X i
  hL : 0 < L
  hC : 0 ≤ C
  hv : ∀ i, v (i+1) = W i (v i)
  unit : ∀ i, ‖v i‖ = 1
  hw : ∀ i x, ‖W i x‖ ≤ ‖x‖
  ha : ∀ t, 0 ≤ t → ∀ x, ‖A t x‖ ≤ ‖x‖
  ν : ℕ → Measure ℝ
  prob : ∀ i, IsProbabilityMeasure (ν i)
  supp : ∀ i, ∀ᵐ x ∂ν i, 0 ≤ x
  finite : ∀ i, Integrable (fun x => x) (ν i)
  form : ∀ i, (∫ x, x ∂ν i) ≤ L^2 * C * X i
  spectral : ∀ i t, 0 ≤ t →
      ‖A t (v (i+1)) - v (i+1)‖^2 =
        ∫ x, (1-exp (-(t/(2*L^2)*x)))^2 ∂ν i

namespace History
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : History E) {h : ℕ}

def state (t : Fin h → ℝ) : ℕ → E
  | 0 => D.v 0
  | i+1 => D.A (clock t i) (D.W i (state t i))

theorem clock_nonneg {t : Fin h → ℝ} (ht : t ∈ SewnFlags.positiveDurations h) (i : ℕ) :
    0 ≤ clock t i := by
  unfold clock
  split
  · exact (ht _).le
  · exact le_rfl

theorem estimate {t : Fin h → ℝ} (ht : t ∈ SewnFlags.positiveDurations h) :
    ‖D.state t h - D.v h‖ ≤ ∑ i ∈ Finset.range h,
      ‖D.A (clock t i) (D.v (i+1))-D.v (i+1)‖ ∧
    ∑ i ∈ Finset.range h, ‖D.A (clock t i) (D.v (i+1))-D.v (i+1)‖ ≤
      ∑ i ∈ Finset.range h, √(clock t i * D.C * D.X i / 2) := by
  constructor
  · exact LocalLaws.history_distance (fun i => D.A (clock t i)) (fun i => D.W i) D.v
      (D.state t) rfl (fun i x y => by rw [←map_sub]; exact D.hw _ _)
      (fun i x y => by rw [←map_sub]; exact D.ha _ (clock_nonneg ht _) _)
      (fun i => rfl) D.hv h
  apply Finset.sum_le_sum
  intro i _
  haveI := D.prob i
  have ht' := clock_nonneg ht i
  have hl := D.hL
  rw [←Real.sqrt_sq (norm_nonneg _),D.spectral i _ ht']
  refine (LocalLaws.heat_step (D.ν i) (D.supp i) (D.finite i)
    (show 0 ≤ clock t i/(2*D.L^2) by positivity) (D.form i)).trans_eq ?_
  congr 1
  field_simp

theorem history (hh : 0 < h) {μ : ℝ} (hm : 0 < μ) :
    let d := fun i : Fin h => μ^2 + D.X i.val
    let δ := (2*(h:ℝ)^2*(1+D.C))⁻¹
    let B := cost d (fun t => ‖D.state t h‖)
    ENNReal.ofReal ((1-exp (-δ))^h/4 * ∏ i,(d i)⁻¹) ≤ B ∧
      B ≤ ENNReal.ofReal (∏ i,(d i)⁻¹) := by
  intro d δ B
  have hc := D.hC
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hd (i : Fin h) : 0 < d i := add_pos_of_pos_of_nonneg (by positivity) (D.hX _)
  apply box d hd _ _ (show 0 < δ by unfold δ; positivity)
  · intro t ht hbox
    have hsum := (D.estimate ht).1.trans (D.estimate ht).2
    have hsmall : ‖D.state t h - D.v h‖ ≤ 1/2 := by
      refine hsum.trans (le_trans (b := ∑ _i ∈ Finset.range h, 1/(2*(h:ℝ))) ?_ ?_)
      · apply Finset.sum_le_sum
        intro i hi
        let j : Fin h := ⟨i,Finset.mem_range.mp hi⟩
        have he : clock t i = t j := dif_pos (Finset.mem_range.mp hi)
        have hbound : clock t i * D.X i ≤ δ := by
          rw [he]
          exact (mul_le_mul_of_nonneg_left (show D.X i ≤ d j from
            le_add_of_nonneg_left (sq_nonneg μ)) (ht _).le).trans
            ((le_div_iff₀ (hd j)).mp (hbox j))
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity,?_⟩
        rw [mul_right_comm]
        apply le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbound hc) (by norm_num))
        unfold δ
        field_simp
        linarith
      · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        exact le_of_eq (by field_simp)
    have hn := norm_sub_norm_le (D.v h) (D.state t h)
    rw [norm_sub_rev,D.unit] at hn
    linarith
  · intro t ht
    refine ⟨norm_nonneg _,?_⟩
    suffices ∀ n, ‖D.state t n‖ ≤ 1 from this h
    intro n
    induction n with
    | zero => simp [state,D.unit]
    | succ n ih => exact (D.ha _ (clock_nonneg ht _) _).trans ((D.hw n _).trans ih)

end History
end UV.Inclusive

import UV.ContinueWilsonChargedSlice
import UV.ContinueWilsonLengthFourier

/-! Reassemble all four charged momentum components for any finite list
of one-visit traces in the same direction. All of them see one common
signed length frequency and a single integral over that length. -/

noncomputable section
open Finset Real
open scoped ENNReal
open UV.SectorPlane
namespace UV

theorem wilson_independent_sums {n : ℕ} {K : Fin n → Type*} (f : (i : Fin n) → K i → ℝ≥0∞) :
    (∑' k : (i : Fin n) → K i, ∏ i, f i (k i)) = ∏ i, ∑' q, f i q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←(Fin.consEquiv K).tsum_eq,ENNReal.tsum_prod']
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ih]

theorem wilson_shared_axial_uniform (r : ℕ) (W : ℤ → ℝ≥0∞) (hW : (∑' k,W k)<∞) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∀ (σ : Fin r → Bool) (q : ℤ),
      (∑' m : Fin r → ℤ, W ((∑ i, if σ i then m i else -(m i))+q) *
        ENNReal.ofReal (∏ i, wilsonAxialDecay (m i))) ≤ C := by
  cases r with
  | zero =>
    refine ⟨_,hW,fun σ q => ?_⟩
    simpa using (ENNReal.le_tsum q (f:=W))
  | succ n =>
    cases n with
    | zero =>
      refine ⟨_,hW,fun σ q => ?_⟩
      let e : ℤ ≃ (Fin 1 → ℤ) :=
        ⟨fun k _ => k, fun m => m 0,fun _ => rfl,fun m => funext fun i => congrArg m (Subsingleton.elim 0 i)⟩
      rw [←e.tsum_eq]
      have he : (∑' k : ℤ, W ((if σ 0 then k else -k)+q)) = ∑' k,W k := by
        cases h : σ 0
        · exact ((Equiv.neg ℤ).trans (Equiv.addRight q)).tsum_eq W
        · exact (Equiv.addRight q).tsum_eq W
      apply le_trans _ he.le
      apply ENNReal.tsum_le_tsum
      intro k
      change W ((∑ i : Fin 1, if σ i then k else -k)+q) * ENNReal.ofReal (∏ _ : Fin 1, wilsonAxialDecay k) ≤ _
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]
      apply mul_le_of_le_one_right'
      rw [←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      unfold wilsonAxialDecay
      exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg (k:ℝ)])
    | succ n =>
      let p := 1+((n+1:ℕ):ℝ)⁻¹
      refine ⟨_,?_,fun σ q => wilson_shared_axial_product_bound (Nat.succ_pos n) σ W q⟩
      have hp : 1<p := by
        apply lt_add_of_pos_right
        exact inv_pos.mpr (by positivity)
      exact ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top hW (ENNReal.pow_lt_top (wilson_axial_decay_lp hp)))

/-- Uniformity includes all signs and any integral frequency offset. This
is the absolute sum in every charged momentum, after one length integral. -/
theorem wilson_shared_charged_uniform (r : ℕ) (j : Fin 4) (W : ℤ → ℝ≥0∞)
    (hW : (∑' k,W k)<∞) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∀ (σ : Fin r → Bool) (q : ℤ),
      (∑' k : Fin r → Fin 4 → ℤ, W ((∑ i, if σ i then k i j else -(k i j))+q) *
        ∏ i, ENNReal.ofReal (wilsonChargedFactor (k i))) ≤ C := by
  obtain ⟨A,hA,ha⟩ := wilson_shared_axial_uniform r W hW
  refine ⟨(106:ℝ≥0∞)^r*A, ENNReal.mul_lt_top (by finiteness) hA,fun σ q => ?_⟩
  let E : ((Fin r → ℤ) × (Fin r → OrderedHopWinding)) ≃ (Fin r → Fin 4 → ℤ) :=
    (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => ℤ) (fun _ => OrderedHopWinding)).symm.trans
      (Equiv.piCongrRight (fun _ => Fin.insertNthEquiv (fun _ : Fin 4 => ℤ) j))
  let w := fun (m : Fin r → ℤ) => W ((∑ i, if σ i then m i else -(m i))+q)
  rw [←E.tsum_eq,ENNReal.tsum_prod']
  calc
    _ = ∑' m : Fin r → ℤ, w m * ∏ i, ∑' k : OrderedHopWinding,
        ENNReal.ofReal (wilsonChargedFactor (j.insertNth (m i) k)) := by
      apply tsum_congr
      intro m
      change (∑' l : Fin r → OrderedHopWinding, W ((∑ i, if σ i then (j.insertNth (m i) (l i) : Fin 4 → ℤ) j
        else -((j.insertNth (m i) (l i) : Fin 4 → ℤ) j))+q) *
        ∏ i, ENNReal.ofReal (wilsonChargedFactor (j.insertNth (m i) (l i)))) = _
      simp only [Fin.insertNth_apply_same,ENNReal.tsum_mul_left,w]
      rw [wilson_independent_sums (fun i k => ENNReal.ofReal (wilsonChargedFactor (j.insertNth (m i) k)))]
    _ ≤ ∑' m, (106:ℝ≥0∞)^r * (w m * ENNReal.ofReal (∏ i, wilsonAxialDecay (m i))) := by
      apply ENNReal.tsum_le_tsum
      intro m
      have hf (i : Fin r) : (∑' k : OrderedHopWinding, ENNReal.ofReal (wilsonChargedFactor (j.insertNth (m i) k))) ≤
          106 * ENNReal.ofReal (wilsonAxialDecay (m i)) := by
        apply (wilson_charged_perpendicular_sum j (m i)).trans_eq
        rw [show (106:ℝ≥0∞)=ENNReal.ofReal 106 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
        simp [wilsonAxialDecay,div_eq_mul_inv]
      apply (mul_le_mul_left' (prod_le_prod' (fun i _ => hf i)) (w m)).trans_eq
      rw [prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => by unfold wilsonAxialDecay; positivity)]
      ac_rfl
    _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_left' (ha σ q) _

end UV

import UV.ContinueWilsonChargedLoops
import Mathlib.Analysis.PSeries

/-! Several one-visit traces in one Wilson direction share one length.
The Fourier weight sees the signed sum of their axial frequencies. -/

noncomputable section
open Real Finset
open scoped ENNReal
namespace UV

def wilsonAxialDecay (m : ℤ) : ℝ := (1 + |(m:ℝ)|)⁻¹

theorem wilson_axial_decay_lp {p : ℝ} (hp : 1 < p) :
    (∑' m : ℤ, ENNReal.ofReal ((wilsonAxialDecay m)^p)) < ∞ := by
  have hf (m : ℤ) : 0 ≤ (wilsonAxialDecay m)^p := rpow_nonneg (by unfold wilsonAxialDecay; positivity) _
  have hs := (Real.summable_abs_int_rpow hp).add (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  have hsum : Summable (fun m : ℤ => (wilsonAxialDecay m)^p) := by
    apply hs.of_nonneg_of_le hf
    intro m
    by_cases hm : m=0
    · subst m
      simpa [wilsonAxialDecay] using (rpow_nonneg (x:=0) (by norm_num) (-p))
    have hm' : 0 < |(m:ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
    simp only [if_neg hm,add_zero,wilsonAxialDecay,inv_rpow (by positivity : 0≤1+|(m:ℝ)|),
      rpow_neg hm'.le]
    exact inv_anti₀ (rpow_pos_of_pos hm' _) (rpow_le_rpow hm'.le (by linarith) (by linarith))
  rw [←ENNReal.ofReal_tsum_of_nonneg hf hsum]
  exact ENNReal.ofReal_lt_top

private theorem product_omit {n : ℕ} (hn : 0<n) (v : Fin (n+1) → ℝ) (hv : ∀ i, 0 < v i) :
    (∏ i, v i) ≤ ∑ j : Fin (n+1), ∏ i : Fin n, (v (j.succAbove i))^(1+(n:ℝ)⁻¹) := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ v univ_nonempty
  let s := ∏ i : Fin n, v (j.succAbove i)
  have hs : 0<s := prod_pos fun i _ => hv _
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hpow : (v j)^n ≤ s := calc
    _ = ∏ _ : Fin n, v j := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => (hv j).le) (fun i _ => hj _ (mem_univ _))
  have hfrac : v j ≤ s^(n:ℝ)⁻¹ := by
    have h := rpow_le_rpow (pow_nonneg (hv _).le n) hpow (inv_pos.mpr hn').le
    rwa [←rpow_natCast_mul (hv _).le,mul_inv_cancel₀ hn'.ne',rpow_one] at h
  rw [Fin.prod_univ_succAbove v j]
  apply le_trans _ (single_le_sum (f:=fun j : Fin (n+1) => ∏ i : Fin n, (v (j.succAbove i))^(1+(n:ℝ)⁻¹))
    (fun j _ => prod_nonneg fun i _ => rpow_nonneg (hv _).le _) (mem_univ j))
  change v j * s ≤ ∏ i : Fin n, (v (j.succAbove i))^(1+(n:ℝ)⁻¹)
  rw [Real.finset_prod_rpow univ (fun i : Fin n => v (j.succAbove i)) (fun _ _ => (hv _).le)]
  change v j * s ≤ s^(1+(n:ℝ)⁻¹)
  rw [rpow_add hs,rpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_left hfrac hs.le

private theorem sum_signed_offset (W : ℤ → ℝ≥0∞) (σ : Bool) (q : ℤ) :
    (∑' k : ℤ, W ((if σ then k else -k)+q)) = ∑' k, W k := by
  cases σ
  · exact ((Equiv.neg ℤ).trans (Equiv.addRight q)).tsum_eq W
  · exact (Equiv.addRight q).tsum_eq W

private theorem omitted_convolution {n : ℕ} (j : Fin (n+1)) (f W : ℤ → ℝ≥0∞)
    (σ : Fin (n+1) → Bool) (q : ℤ) :
    (∑' m : Fin (n+1) → ℤ, W ((∑ i, if σ i then m i else -(m i))+q) *
      ∏ i : Fin n, f (m (j.succAbove i))) = (∑' k, W k) * (∑' k, f k)^n := by
  rw [←(Fin.insertNthEquiv (fun _ : Fin (n+1) => ℤ) j).tsum_eq,ENNReal.tsum_prod',ENNReal.tsum_comm]
  calc
    _ = ∑' l : Fin n → ℤ, (∑' k, W k)*(∏ i, f (l i)) := by
      apply tsum_congr
      intro l
      simp only [Fin.insertNthEquiv,Equiv.coe_fn_mk]
      have hs (k : ℤ) := Fin.sum_univ_succAbove (fun i => if σ i then (j.insertNth k l : Fin (n+1) → ℤ) i else -((j.insertNth k l : Fin (n+1) → ℤ) i)) j
      simp_rw [hs]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      simp_rw [add_assoc]
      rw [ENNReal.tsum_mul_right,sum_signed_offset]
    _ = _ := by rw [ENNReal.tsum_mul_left,wilson_joint_visit_sum]

/-- Finite for every absolutely summable shared-length Fourier weight,
uniformly in the transfer q and all hop orientations. The number of loops is n+1. -/
theorem wilson_shared_axial_product_bound {n : ℕ} (hn : 0<n) (σ : Fin (n+1) → Bool)
    (W : ℤ → ℝ≥0∞) (q : ℤ) :
    let p := 1 + (n:ℝ)⁻¹
    (∑' m : Fin (n+1) → ℤ, W ((∑ i, if σ i then m i else -(m i))+q) *
      ENNReal.ofReal (∏ i, wilsonAxialDecay (m i))) ≤
      (n+1:ℝ≥0∞) * ((∑' k, W k) * (∑' k, ENNReal.ofReal ((wilsonAxialDecay k)^p))^n) := by
  intro p
  let f := fun k => ENNReal.ofReal ((wilsonAxialDecay k)^p)
  let a := fun (m : Fin (n+1) → ℤ) => W ((∑ i, if σ i then m i else -(m i))+q)
  calc
    _ ≤ ∑' m, ∑' j : Fin (n+1), a m * ∏ i : Fin n, f (m (j.succAbove i)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [ENNReal.tsum_mul_left,tsum_fintype]
      apply mul_le_mul_left'
      have h := product_omit hn (fun i => wilsonAxialDecay (m i)) (fun i => by unfold wilsonAxialDecay; positivity)
      apply (ENNReal.ofReal_le_ofReal h).trans_eq
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => prod_nonneg fun _ _ => rpow_nonneg (by unfold wilsonAxialDecay; positivity) _)]
      apply sum_congr rfl
      intro j _
      exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => rpow_nonneg (by unfold wilsonAxialDecay; positivity) _)
    _ = ∑' _j : Fin (n+1), (∑' k, W k) * (∑' k, f k)^n := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun j => omitted_convolution j f W σ q
    _ = _ := by simp [f]

theorem wilson_shared_axial_finite {n : ℕ} (hn : 0<n) (σ : Fin (n+1) → Bool)
    (W : ℤ → ℝ≥0∞) (hW : (∑' k, W k)<∞) (q : ℤ) :
    (∑' m : Fin (n+1) → ℤ, W ((∑ i, if σ i then m i else -(m i))+q) *
      ENNReal.ofReal (∏ i, wilsonAxialDecay (m i))) < ∞ := by
  apply (wilson_shared_axial_product_bound hn σ W q).trans_lt
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  exact ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top hW
    (ENNReal.pow_lt_top (wilson_axial_decay_lp (by linarith [inv_pos.mpr hn'] : 1<1+(n:ℝ)⁻¹))))

end UV

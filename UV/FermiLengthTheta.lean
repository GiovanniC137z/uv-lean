import UV.ContinueNormalHolonomyTheta
import UV.ContinueCollarAngular

/-! Square four-torus with a flat Wilson angle on the first cycle.
The dual sum keeps the full four-dimensional winding vector. -/
noncomputable section
open Real Filter Set UV.ContinueNormalHolonomy UV.ContinueCollarAngular
namespace UV.Length

abbrev Grid := Fin 4 → ℤ
def sq (n : Grid) := ∑ i, (n i : ℝ)^2
def shift (θ : ℝ) (i : Fin 4) : ℝ := if i = 0 then -θ/(2*π) else 0
def momSq (h θ : ℝ) (n : Grid) :=
  ∑ i, ((2*π*(n i : ℝ)+(if i=0 then θ else 0))/h)^2
def amplitude (h t : ℝ) (n : Grid) := exp (-h^2/(4*t)*sq n)
def wind (h t θ : ℝ) (n : Grid) := amplitude h t n * cos ((n 0:ℝ)*θ)
def trace (h t θ : ℝ) := ∑' n, exp (-t*momSq h θ n)
def volumeFactor (h : ℝ) := h^4/(4*π)^2

theorem product_hasSum {d : ℕ} (f : Fin d → ℤ → ℝ) (hf : ∀ i, Summable (f i)) :
    HasSum (fun n : Fin d → ℤ => ∏ i, f i (n i)) (∏ i, ∑' k, f i k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).hasSum_iff.mp
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ)
    have H := (summable_mul_of_summable_norm (hf 0).norm ht.summable.norm).hasSum
    rw [← tsum_mul_tsum_of_summable_norm (hf 0).norm ht.summable.norm,
      ht.tsum_eq] at H
    rw [Fin.prod_univ_succ (fun i => ∑' k, f i k)]
    exact H.congr_fun (fun k => by simp [Fin.consEquiv,Fin.prod_univ_succ])

theorem sq_nonnegative (n : Grid) : 0 ≤ sq n := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem gap {n : Grid} (hn : n ≠ 0) : 1 ≤ sq n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change n i ≠ 0 at hi
  have h : (1:ℝ) ≤ (n i:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ (n i)^2 by
      rcases hi.lt_or_gt with l|l
      · nlinarith [show n i ≤ -1 by omega]
      nlinarith [show n i ≥ 1 by omega])
  exact h.trans (Finset.single_le_sum (f:=fun k => (n k:ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem gauss_grid {s : ℝ} (hs : 0 < s) :
    Summable (fun n : Grid => exp (-s*sq n)) ∧
    (∑' n : Grid, exp (-s*sq n)) ≤ (2 + √(π/s))^4 := by
  have h := shifted_angular_gaussian_bound hs 0
  simp only [add_zero] at h
  have ht := product_hasSum (fun (_ : Fin 4) (k : ℤ) => exp (-s*(k:ℝ)^2)) (fun _ => h.1)
  simp only [← Real.exp_sum,←Finset.mul_sum,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] at ht
  exact ⟨ht.summable,ht.tsum_eq.trans_le
    (pow_le_pow_left₀ (tsum_nonneg fun _ => (exp_pos _).le) h.2 _)⟩

theorem heat_modes {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (θ : ℝ) :
    let v := t*(2*π/h)^2
    HasSum (fun n : Grid => exp (-t*momSq h θ n))
      (∏ i, normalTheta v (shift θ i)) := by
  intro v
  have hv : 0 < v := by unfold v; positivity
  have H := product_hasSum (fun i (k : ℤ) => exp (-v*((k:ℝ)-shift θ i)^2))
    (fun i => by simpa only [sub_eq_add_neg] using (shifted_angular_gaussian_bound hv (-shift θ i)).1)
  refine H.congr_fun fun n => ?_
  rw [← Real.exp_sum,momSq,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp [v,shift]
  split <;> field_simp <;> ring

theorem wind_modes {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (θ : ℝ) :
    let v := t*(2*π/h)^2
    HasSum (wind h t θ)
      (∏ i, ∑' k : ℤ, exp (-π^2/v*(k:ℝ)^2) * cos (2*π*(k:ℝ)*shift θ i)) := by
  intro v
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < π^2/v := by positivity
  have H := product_hasSum (fun i (k : ℤ) => exp (-π^2/v*(k:ℝ)^2) * cos (2*π*(k:ℝ)*shift θ i))
    (fun i => by
      have G := (shifted_angular_gaussian_bound hw 0).1
      simp only [add_zero] at G
      refine Summable.of_norm_bounded G (fun k => ?_)
      rw [norm_mul,norm_of_nonneg (exp_pos _).le,norm_eq_abs,neg_div]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _))
  apply H.congr_fun
  intro n
  unfold wind amplitude sq
  rw [Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum]
  congr 1
  · rw [show -π^2/v = -h^2/(4*t) by unfold v; field_simp; norm_num]
  rw [Finset.prod_eq_single (0:Fin 4)]
  · simp only [shift,if_true]
    rw [show 2*π*(n 0:ℝ)*(-θ/(2*π)) = -((n 0:ℝ)*θ) by field_simp,cos_neg]
  · intro i _ hi
    simp [shift,hi]
  simp

theorem poisson {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (θ : ℝ) :
    trace h t θ = volumeFactor h/t^2 * ∑' n, wind h t θ n := by
  have hv : 0 < t*(2*π/h)^2 := by positivity
  unfold trace volumeFactor
  rw [(heat_modes hh ht θ).tsum_eq,(wind_modes hh ht θ).tsum_eq]
  simp_rw [normalTheta_poisson hv]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (by positivity)]
  field_simp
  ring

end UV.Length

import UV.ZeroCollarTail

/-! Group the bilateral integer sum about zero. No summation of the uniform radial error over an infinite set is used. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

def sample (F : ℝ → ℝ) (a : ℝ) (j : ℤ) := F (((j:ℝ)-a)^2)

def angular (F : ℝ → ℝ) (a : ℝ) := ∑' j,sample F a j

def loss (F : ℝ → ℝ) (a : ℝ) := angular F 0-angular F a

def partialLoss (F : ℝ → ℝ) (a : ℝ) (n : ℕ) :=
  F 0-F (a^2)+∑ i∈Finset.range n,paired F a ((i:ℝ)+1)

variable {F : ℝ → ℝ} {a : ℝ}

theorem angular_period (F : ℝ → ℝ) (a : ℝ) (m : ℤ) :
    angular F (a+m)=angular F a := by
  unfold angular
  rw [←(Equiv.addRight m).tsum_eq (f:=sample F (a+m))]
  apply tsum_congr
  intro j
  simp only [sample,Equiv.coe_addRight,Int.cast_add,add_sub_add_right_eq_sub]

theorem loss_frac (F : ℝ → ℝ) (a : ℝ) : loss F (Int.fract a)=loss F a := by
  unfold loss
  rw [←angular_period F (Int.fract a) ⌊a⌋,Int.fract_add_floor]

theorem loss_limit (h₀ : Summable (sample F 0)) (ha : Summable (sample F a)) :
    Tendsto (partialLoss F a) atTop (𝓝 (loss F a)) := by
  let d := fun j : ℤ => sample F 0 j-sample F a j
  have hd : HasSum d (loss F a) := h₀.hasSum.sub ha.hasSum
  have h := (hd.nat_add_neg.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub
    (tendsto_const_nhds (x:=d 0))
  rw [add_sub_cancel_right] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Finset.sum_range_succ',d,sample,partialLoss]
  push_cast
  simp only [sub_zero,neg_sq,zero_sub,zero_pow (by decide : (2:ℕ)≠0)]
  have he (i : ℕ) :
      (F (((i:ℝ)+1)^2)-F (((i:ℝ)+1-a)^2))+
        (F (((i:ℝ)+1)^2)-F ((-((i:ℝ)+1)-a)^2))=paired F a (i+1) := by
    rw [paired,show (-((i:ℝ)+1)-a)^2=((i:ℝ)+1+a)^2 by ring]
    ring
  simp only [he]
  ring

theorem partial_step (F : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    partialLoss F a (n+1)-partialLoss F a n=paired F a ((n:ℝ)+1) := by
  rw [partialLoss,partialLoss,Finset.sum_range_succ]
  ring

theorem partial_distance (h : Control F) (ha : 0≤a) (hb : a≤1)
    {n m : ℕ} (hn : 1≤n) (hm : n≤m) :
    |partialLoss F a m-partialLoss F a n| ≤ reservoir F a n-reservoir F a m := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hu : (1:ℝ)≤m := by exact_mod_cast hn.trans hm
    have hh := tail_step h ha hb hu
    rw [←partial_step] at hh
    rw [Nat.cast_succ]
    exact (abs_sub_le _ (partialLoss F a m) _).trans ((add_le_add hh ih).trans_eq (by ring))

theorem angular_tail (h : Control F) (ha : 0≤a) (hb : a≤1)
    (hs : ∀ b,Summable (sample F b)) {n : ℕ} (hn : 1≤n) :
    |loss F a-partialLoss F a n| ≤ 540/√(n:ℝ) := by
  apply le_of_tendsto (((loss_limit (hs 0) (hs a)).sub_const _).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  have h₁ := reservoir_bounds h ha hb (show (1:ℝ)≤n by exact_mod_cast hn)
  have h₂ := reservoir_bounds h ha hb (show (1:ℝ)≤m by exact_mod_cast hn.trans hm)
  exact (partial_distance h ha hb hn hm).trans ((sub_le_self _ h₂.1).trans h₁.2)

end UV.QuarticTrace
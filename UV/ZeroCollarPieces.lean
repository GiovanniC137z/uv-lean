import UV.ZeroCollarForm
import UV.ContinueCollarWirtinger

/-! Subdivide a physical radial interval into equal pieces. Forced interior zeros yield the sharp Dirichlet cost including the smallest potential on the interval. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x a b : ℝ} {n : ℕ}

def cut (a b : ℝ) (n i : ℕ) := a+(b-a)*(i:ℝ)/n

theorem cut_zero (a b : ℝ) (n : ℕ) : cut a b n 0=a := by simp [cut]

theorem cut_last (a b : ℝ) (hn : 0<n) : cut a b n n=b := by
  have h : (n:ℝ)≠0 := by positivity
  simp [cut,h]

theorem cut_step (a b : ℝ) (n i : ℕ) :
    cut a b n (i+1)-cut a b n i=(b-a)/n := by
  unfold cut
  push_cast
  ring

theorem cut_strict (hab : a<b) (hn : 0<n) : StrictMono (cut a b n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [←sub_pos,cut_step]
  exact div_pos (sub_pos.mpr hab) (by positivity)

theorem cut_bounds (hab : a<b) (hn : 0<n) {i : ℕ} (hi : i<n) :
    a≤cut a b n i ∧ cut a b n i<cut a b n (i+1) ∧ cut a b n (i+1)≤b := by
  have h := cut_strict hab hn
  exact ⟨(cut_zero a b n).symm.trans_le (h.monotone (Nat.zero_le i)),
    h (Nat.lt_succ_self i),(h.monotone hi).trans_eq (cut_last a b hn)⟩

theorem cut_integrable {f : ℝ → ℝ} (hab : a<b) (hn : 0<n)
    (h : IntervalIntegrable f volume a b) {i : ℕ} (hi : i<n) :
    IntervalIntegrable f volume (cut a b n i) (cut a b n (i+1)) := by
  obtain ⟨hl,hm,hr⟩ := cut_bounds hab hn hi
  apply h.mono_set
  rw [uIcc_of_le hab.le,uIcc_of_le hm.le]
  exact Icc_subset_Icc hl hr

theorem cut_sum {f : ℝ → ℝ} (hab : a<b) (hn : 0<n) (h : IntervalIntegrable f volume a b) :
    (∑ i∈Finset.range n,∫ r in cut a b n i..cut a b n (i+1),f r)=∫ r in a..b,f r := by
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=cut a b n) (n:=n)
    (fun i hi => cut_integrable hab hn h (i:=i) hi),cut_zero,cut_last _ _ hn]

theorem local_cost (hx : 0≤x) (ha : 0≤a) (hab : a<b) (hb : b≤1)
    (u g : ℝ → ℝ) (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt u (g r) r)
    (hi : IntervalIntegrable (quad x u g) volume a b) (hl : u a=0) (hr : u b=0)
    (w : ℝ) (hw : w≤wall x b) :
    ((π/(b-a))^2+w)*(∫ r in a..b,u r^2) ≤ ∫ r in a..b,quad x u g r := by
  have hh := dirichlet_wirtinger hab u g hu.continuousOn
    (fun r hy => hd r ⟨ha.trans_lt hy.1,hy.2.trans_le hb⟩) hl hr
    (hg.intervalIntegrable _ _) ((hg.pow 2).intervalIntegrable _ _)
  rw [add_mul]
  apply (add_le_add hh (le_refl (w*∫ r in a..b,u r^2))).trans
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
    ((hg.pow 2).intervalIntegrable a b) (((hu.pow 2).intervalIntegrable a b).const_mul _)]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    (((hg.pow 2).intervalIntegrable a b).add (((hu.pow 2).intervalIntegrable a b).const_mul _)) hi
  intro r hy
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hw.trans (wall_le hx (ha.trans_lt hy.1) hy.2.le)) (sq_nonneg _))

end UV.QuarticTrace
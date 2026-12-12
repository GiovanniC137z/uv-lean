import UV.ShellHeatSup

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

def outward (n : ℕ) (ht : 0 < T) : Test T where
  F s q := G n (T+s) (-q)
  time s q := G n (T+s) (-q) * (-N n/(T+s) + -q/(4*(T+s)^2))
  first s q := G n (T+s) (-q)/(4*(T+s))
  second s q := G n (T+s) (-q)/(4*(T+s))^2
  dt s hs q := by
    have h : 0 < T+s := by linarith [hs.1]
    convert (G_dt (n:=n) h (-q)).comp s ((hasDerivAt_id' s).const_add T) using 1
    ring
  dx s hs q := by
    have h : 0 < T+s := by linarith [hs.1]
    convert (G_dx (n:=n) h (-q)).comp q ((hasDerivAt_id' q).neg) using 1
    ring
  dxx s hs q := by
    have h : 0 < T+s := by linarith [hs.1]
    convert ((G_dx (n:=n) h (-q)).comp q ((hasDerivAt_id' q).neg)).div_const (4*(T+s)) using 1
    field_simp
  regular g hg := by
    have h : ∀ x ∈ (Icc 0 T ×ˢ (univ : Set ℝ)), 0 < T+x.1 :=
      fun x hx => by linarith [hx.1.1]
    simp only [mem_insert_iff,mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl <;> simp only [G] <;>
      fun_prop (disch := intro x hx; have := h x hx; positivity)

def tailRow (s : ℝ) (x z : V n) := K.p s x z * exp (‖z-x‖^2/(8*s))

theorem tail_int (ht : 0 < T) (x : V n) : Integrable (tailRow K T x) (μ n) := by
  have hc : Continuous (K.p T x) := (K.spatial ht).comp (continuous_const.prodMk continuous_id)
  apply int
  exact hc.mul (by fun_prop)

theorem Neumann.exp_moment (hx : x ∈ B n) (ht : 0 < T) :
    (∫ z, tailRow K T x z ∂μ n) ≤ (2:ℝ)^(N n) := by
  have A (s) (hs : s ∈ Ioo 0 T) (q : ℝ) (_ : 0 ≤ q) :
      (outward n ht).heat n s q ≤ 0 := by
    have := add_pos ht hs.1
    simp only [Test.heat,outward,N]
    apply le_of_eq
    field_simp
    ring
  have D (s) (hs : s ∈ Ioo 0 T) (q : ℝ) (_ : 0 ≤ q) :
      0 ≤ (outward n ht).first s q := by
    have := hs.1
    simp only [outward,G]
    positivity
  have h := K.upper_test hx hx ht _ A D
  simp only [outward,G,neg_neg,sub_self,norm_zero,add_zero,zero_pow (by decide : 2≠0),
    zero_div,exp_zero,mul_one,show 4*(T+T) = 8*T by ring] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (T+T)^(-N n))
  rw [← integral_const_mul]
  have he : (T+T)^(-N n)*(2:ℝ)^(N n) = T^(-N n) := by
    rw [← two_mul,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le,
      mul_right_comm,← Real.rpow_add (by norm_num : (0:ℝ) < 2),neg_add_cancel,Real.rpow_zero,one_mul]
  rw [he]
  apply le_trans _ h
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  unfold tailRow
  ring

end UV.ShellHeat

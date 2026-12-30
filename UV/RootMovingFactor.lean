import UV.RootLogPowerTime
import UV.RootGammaLimit

/-! Exact factorization of the moving-threshold cost. All constants
are independent of the short-time variable, including at critical order. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.RootVisits

def threshold (β γ L : ℝ) := β*L+γ*log L
def excursion (n : ℕ) (T β γ t : ℝ) :=
  t^(-1-(n:ℝ)/2) * probability n t (threshold β γ (log (T/t)))

theorem log_one {t T : ℝ} (ht : t ∈ Ioc 0 (T/exp 1)) :
    1 ≤ log (T/t) := by
  have h := (le_div_iff₀ (exp_pos _)).mp ht.2
  rw [mul_comm] at h
  have hT := lt_of_lt_of_le (mul_pos (exp_pos _) ht.1) h
  exact (le_log_iff_exp_le (div_pos hT ht.1)).mpr ((le_div_iff₀ ht.1).mpr h)

theorem threshold_range {β γ L : ℝ} (hb : 0 < β) (hg : 0 ≤ γ) (hl : 1 ≤ L) :
    β ≤ threshold β γ L ∧ threshold β γ L/L ∈ Icc β (β+γ) := by
  have hL := zero_lt_one.trans_le hl
  have h : β*L ≤ threshold β γ L := le_add_of_nonneg_right (mul_nonneg hg (log_nonneg hl))
  refine ⟨(le_mul_of_one_le_right hb.le hl).trans h,(le_div_iff₀ hL).mpr h,?_⟩
  rw [div_le_iff₀ hL,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hL]) hg)

theorem scale_exp {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioc 0 (T/exp 1)) (β γ : ℝ) :
    exp (-threshold β γ (log (T/t))) =
      T^(-β) * t^β * (log (T/t))^(-γ) := by
  rw [rpow_def_of_pos hT, rpow_def_of_pos ht.1,
    rpow_def_of_pos (zero_lt_one.trans_le (log_one ht)),←exp_add,←exp_add]
  unfold threshold
  rw [log_div hT.ne' ht.1.ne']
  ring_nf

theorem cost_exact {n : ℕ} (hn : 0 < n) {T t β γ : ℝ} (hT : 0 < T)
    (ht : t ∈ Ioc 0 (T/exp 1)) (hb : 0 < β) (hg : 0 ≤ γ) :
    let a := (n:ℝ)/2
    let L := log (T/t)
    let z := threshold β γ L
    excursion n T β γ t =
      ((z/L)^(a-1) * ratio a z * (T^(-β) / Gamma a)) * logPower T (β-a) (a-1-γ) t := by
  let a := (n:ℝ)/2
  let L := log (T/t)
  let z := threshold β γ L
  have ha : 0 < a := by unfold a;positivity
  have hL : 0 < L := zero_lt_one.trans_le (log_one ht)
  have hz : 0 < z := hb.trans_le (threshold_range hb hg (log_one ht)).1
  change t^(-1-a)*probability n t z =
    ((z/L)^(a-1)*ratio a z*(T^(-β)/Gamma a)) * (t^(β-a-1)*L^(a-1-γ))
  rw [midpoint_tail hn hz.le ht.1,(gamma_translate ha hz).2,scale_exp hT ht,
      div_rpow hz.le hL.le,show a-1-γ=a-1+(-γ) by ring,rpow_add hL,
      show β-a-1= -1-a+β by ring,rpow_add ht.1]
  change t^(-1-a)*(z^(a-1)*(T^(-β)*t^β*L^(-γ))*ratio a z/Gamma a) = _
  field_simp

end UV.RootVisits

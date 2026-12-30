import UV.MarginalProfileIntegral

/-! Conversion of the Gaussian length scale R to the stated depth τ.
Here n = L−1. The logarithm is positive on the entire depth range. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.Marginal

def radius (τ : ℝ) := τ^(-(1/2):ℝ)
def ell (τ : ℝ) := 1+log (1/τ)
def budget (n : ℕ) (m τ : ℝ) :=
  if m = 0 then ell τ^(n+1) else τ^(-m/2) * ell τ^n
def degree (n : ℕ) (m : ℝ) := if m = 0 then n+1 else n
def pref (m τ : ℝ) := if m = 0 then 1 else τ^(-m/2)

theorem radius_power {τ : ℝ} (ht : 0 < τ) (m : ℝ) :
    radius τ ^ m = τ^(-m/2) := by
  rw [radius,←rpow_mul ht.le,show (-(1/2):ℝ)*m = -m/2 by ring]

theorem rescale {τ : ℝ} (ht : 0 < τ) (x : ℝ) : -(x/radius τ)^2 = -τ*x^2 := by
  rw [div_pow,←rpow_natCast (radius τ) 2,radius_power ht,
    show -(↑(2:ℕ):ℝ)/2 = -1 by norm_num,rpow_neg_one,div_inv_eq_mul]
  ring

theorem radius_ge {τ : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) : 1 ≤ radius τ := by
  simpa only [one_rpow] using rpow_le_rpow_of_nonpos ht.1 ht.2
    (by norm_num : (-(1/2):ℝ) ≤ 0)

theorem ell_compare {τ : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) :
    0 < ell τ ∧ ell τ/4 ≤ L (radius τ) ∧ L (radius τ) ≤ 2*ell τ := by
  have hr := radius_ge ht
  have hp := zero_lt_one.trans_le hr
  have e : ell τ = 1+2*log (radius τ) := by
    rw [ell,one_div,log_inv,radius,log_rpow ht.1]
    ring
  have a : log (radius τ) ≤ L (radius τ) := by
    rw [L,abs_of_pos hp]
    exact log_le_log hp (by linarith)
  have b : L (radius τ) ≤ 2+log (radius τ) := by
    rw [L,abs_of_pos hp]
    have h := log_le_log (by positivity : 0 < 2+radius τ)
      (by linarith : 2+radius τ ≤ 3*radius τ)
    rw [log_mul (by norm_num) hp.ne'] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  exact ⟨by linarith [log_nonneg hr],by linarith [log_ge (radius τ)],by linarith [log_nonneg hr]⟩

theorem scale_compare {τ : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) (n : ℕ) (m : ℝ) :
    0 < budget n m τ ∧
    (1/4:ℝ)^(degree n m) * budget n m τ ≤ scale n m (radius τ) ∧
    scale n m (radius τ) ≤ (2:ℝ)^(degree n m) * budget n m τ := by
  have hb : budget n m τ = pref m τ * ell τ^(degree n m) := by
    unfold budget pref degree;split <;> simp
  have hs : scale n m (radius τ) = pref m τ * L (radius τ)^(degree n m) := by
    unfold scale pref degree
    rw [radius_power ht.1]
    split <;> simp
  have hp : 0 < pref m τ := by have := ht.1;unfold pref;split <;> positivity
  obtain ⟨a,b,c⟩ := ell_compare ht
  rw [hb,hs]
  refine ⟨by positivity,?_,?_⟩
  · rw [mul_left_comm,←mul_pow,one_div,inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b _) hp.le
  rw [mul_left_comm (2^_),←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_pos _).le c _) hp.le

end UV.Marginal

import UV.AdditionalMomentPower
import UV.ChargedDiagonalSharp

/-! Optimize the two exponential scales for every real p > 0. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival


def tipCost (p D : ℝ) (n : ℕ) :=
  (2*p/n/exp 1)^(2*p/n) * D^(2*p/n)

theorem optimize {p D a r : ℝ} (hp : 0<p) (hd : 0<D) (ha : 0<a) (hr : 0<r)
    {n : ℕ} (hn : 0<n) :
    (r^(-p))^2 * exp (-a/(D*r^n)) ≤ tipCost p D n * (a^(-p/(n:ℝ)))^2 := by
  let q := 2*p/n
  have hq : 0<q := by unfold q; positivity
  have h := UV.laplace_integrand_inverse_power_bound hq ha
    (show 0<(D*r^n)⁻¹ by positivity)
  rw [←div_eq_mul_inv,inv_rpow (by positivity),rpow_neg (by positivity),inv_inv] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [mul_rpow hd.le (pow_nonneg hr.le _),←rpow_natCast_mul hr.le,
    ←rpow_mul_natCast hr.le,←rpow_mul_natCast ha.le]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [show (n:ℝ)*q=p*2 by dsimp [q]; field_simp,
    show -p/(n:ℝ)*(↑(2:ℕ):ℝ) = -q by unfold q; push_cast; ring,
    show -p*(↑(2:ℕ):ℝ) = -(p*2) by push_cast;ring,Real.rpow_neg hr.le]
  change _ = ((q/exp 1)^q*D^q) * a^(-q)
  have hne := (rpow_pos_of_pos hr (p*2)).ne'
  field_simp

def cost (p : ℝ) := √(tipCost p 256 8 + tipCost p 16 3)

theorem cost_pos {p : ℝ} (hp : 0<p) : 0<cost p := by
  unfold cost tipCost
  positivity

def scales (p : ℝ) (J : AngularCharge) (t : ℝ) :=
  (t*((J:ℤ):ℝ)^2)^(-p/8) + |((J:ℤ):ℝ)|^(-p/3)

theorem scales_pos (p : ℝ) (J : AngularCharge) {t : ℝ} (ht : 0<t) : 0<scales p J t := by
  have hj : ((J:ℤ):ℝ) ≠ 0 := by exact_mod_cast J.property
  unfold scales
  positivity

theorem scales_bound {p t r : ℝ} (hp : 0<p) (ht : 0<t) (hr : r∈Ioc 0 1)
    {J : AngularCharge} (b : ChargedBasis J) :
    (r^(-p))^2 * survival (data b) t r ≤ (cost p * scales p J t)^2 := by
  have hj : ((J:ℤ):ℝ) ≠ 0 := by exact_mod_cast J.property
  have ha := mul_pos ht (sq_pos_of_ne_zero hj)
  have hb := abs_pos.mpr hj
  apply (mul_le_mul_of_nonneg_left (both b ht hr).2 (sq_nonneg _)).trans
  rw [mul_add]
  have g := add_le_add (optimize hp (show (0:ℝ)<256 by norm_num) ha hr.1
    (show 0<8 by decide)) (optimize hp (show (0:ℝ)<16 by norm_num) hb hr.1 (show 0<3 by decide))
  apply g.trans
  have hc : 0≤tipCost p 256 8 := by unfold tipCost; positivity
  have hd : 0≤tipCost p 16 3 := by unfold tipCost; positivity
  rw [mul_pow,cost,sq_sqrt (add_nonneg hc hd),add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hc
    apply pow_le_pow_left₀ (by positivity)
    unfold scales
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  · apply mul_le_mul_of_nonneg_left _ hd
    apply pow_le_pow_left₀ (by positivity)
    unfold scales
    push_cast
    exact le_add_of_nonneg_left (by positivity)

end UV.ChargedSurvival

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-! Small-area velocity estimates, December working revision p. 228.
Use the printed A4 marginal after rotating the fixed velocity to the
first spatial axis. The density normalizer remains explicit. -/

noncomputable section
namespace UV.EditionArea
open MeasureTheory MeasureTheory.Measure Real Set Metric
open scoped ENNReal

abbrev DiskSpace := EuclideanSpace ℝ (Fin 2)

def diskSq (a δ : ℝ) := if a = 0 then a + δ else min (δ^2 / a) (a+δ)

def region (a t δ : ℝ) : Set (ℝ × DiskSpace) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ (p.1 - t)^2 + a * ‖p.2‖ ^ 2 ≤ δ^2}

def conditional (c α a t δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in region a t δ, ENNReal.ofReal (c * (1 - p.1 ^ 2 - ‖p.2‖ ^ 2) ^ α)

def unitDisk := (volume (ball (0:DiskSpace) 1)).toReal
def coef (c α : ℝ) := c * 4 * unitDisk * (2:ℝ)^α

theorem coef_nonneg {c : ℝ} (hc : 0 ≤ c) (α : ℝ) : 0 ≤ coef c α := by
  unfold coef unitDisk
  positivity

private theorem disk_nn {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 < δ) : 0 ≤ diskSq a δ := by
  unfold diskSq
  split <;> positivity

private theorem bounds {a t δ : ℝ} (ha : 0 ≤ a) (ht : a = 1-t^2)
    (hd : 0 < δ) {p : ℝ × DiskSpace} (hp : p ∈ region a t δ) :
    p ∈ closedBall t δ ×ˢ closedBall 0 (√(2*diskSq a δ)) ∧
    1 - p.1^2 - ‖p.2‖^2 ≤ 2 * (a+δ) := by
  obtain ⟨h1,h2⟩ := hp
  have hs : (p.1-t)^2 ≤ δ^2 := by nlinarith [mul_nonneg ha (sq_nonneg ‖p.2‖)]
  have hz : |p.1-t| ≤ δ := by nlinarith [sq_abs (p.1-t)]
  have hsum : |p.1+t| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖p.2‖]
  have he : 1-p.1^2 ≤ 2*(a+δ) := by
    have := mul_le_mul hz hsum (abs_nonneg _) hd.le
    rw [← abs_mul,abs_le] at this
    nlinarith [this.1]
  refine ⟨⟨by simpa [mem_closedBall,Real.dist_eq] using hz,?_⟩,
    by linarith [sq_nonneg ‖p.2‖]⟩
  rw [mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  unfold diskSq
  split
  · linarith
  · rename_i hn
    have hk : ‖p.2‖^2 ≤ δ^2/a := (le_div_iff₀ (lt_of_le_of_ne ha (Ne.symm hn))).mpr
      (by nlinarith [sq_nonneg (p.1-t)])
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (by linarith [sq_nonneg ‖p.2‖]) (by linarith)

/-- The conditional small-area probability, including the cap at a = 0. -/
theorem disk_bound {a t δ c α : ℝ} (ha : 0 ≤ a) (ht : a = 1-t^2)
    (hd : 0 < δ) (hc : 0 ≤ c) (hα : 0 ≤ α) :
    conditional c α a t δ ≤ ENNReal.ofReal (coef c α * δ * (a+δ)^α * diskSq a δ) := by
  have hs := disk_nn ha hd
  have hconst : ∀ p ∈ region a t δ, ENNReal.ofReal (c * (1 - p.1^2 - ‖p.2‖^2)^α) ≤
      ENNReal.ofReal (c * (2 * (a+δ))^α) := by
    intro p hp
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ?_ (bounds ha ht hd hp).2 hα) hc)
    linarith [hp.1]
  have hb : region a t δ ⊆ closedBall t δ ×ˢ closedBall 0 (√(2*diskSq a δ)) :=
    fun _ h => (bounds ha ht hd h).1
  refine le_trans ((setLIntegral_mono measurable_const hconst).trans (lintegral_mono_set hb)) ?_
  rw [setLIntegral_const, show (volume : Measure (ℝ × DiskSpace)) = volume.prod volume from rfl, prod_prod, Real.volume_closedBall,
    Measure.addHaar_closedBall _ _ (sqrt_nonneg _), finrank_euclideanSpace_fin, Real.sq_sqrt (by positivity)]
  rw [show volume (ball (0:DiskSpace) 1) = ENNReal.ofReal unitDisk from
    (ENNReal.ofReal_toReal measure_ball_ne_top).symm]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  unfold coef
  exact le_of_eq (by ring)

def ceiling (c α : ℝ) := coef c α * (2:ℝ)^α * 2

theorem ceiling_nonneg {c : ℝ} (hc : 0 ≤ c) (α : ℝ) : 0 ≤ ceiling c α :=
  mul_nonneg (mul_nonneg (coef_nonneg hc _) (by positivity)) (by norm_num)

private theorem small_rim {a δ c α : ℝ} (ha : 0 ≤ a)
    (hd : 0 < δ) (hc : 0 ≤ c) (hα : 0 ≤ α) (h : a ≤ δ) :
    coef c α * δ * (a+δ)^α * diskSq a δ ≤ ceiling c α * δ^(α+2) := by
  have hn := coef_nonneg hc α
  have hk : diskSq a δ ≤ 2*δ := by
    unfold diskSq
    split
    · linarith
    · exact (min_le_right _ _).trans (by linarith)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (show a+δ ≤ 2*δ by linarith) hα)
    (by positivity)) hk (disk_nn ha hd) (by positivity)) ?_
  rw [Real.mul_rpow (by norm_num) hd.le,Real.rpow_add hd α 2, Real.rpow_two]
  unfold ceiling
  exact le_of_eq (by ring)

theorem large_rim {a δ c α : ℝ} (ha : 0 < a)
    (hd : 0 < δ) (hc : 0 ≤ c) (hα : 0 ≤ α) (h : δ ≤ a) :
    coef c α * δ * (a+δ)^α * diskSq a δ ≤ ceiling c α * δ^3 * a^(α-1) := by
  have hn := coef_nonneg hc α
  have hk : diskSq a δ ≤ δ^2/a := by
    rw [diskSq,if_neg ha.ne']
    exact min_le_left _ _
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (show a+δ ≤ 2*a by linarith) hα)
    (by positivity)) hk (disk_nn ha.le hd) (by positivity)) ?_
  rw [Real.mul_rpow (by norm_num) ha.le,Real.rpow_sub_one ha.ne']
  unfold ceiling
  have hpos : 0 ≤ coef c α * δ * (2 ^ α * a ^ α) * (δ ^ 2 / a) := by positivity
  linarith [show coef c α * 2 ^ α * 2 * δ ^ 3 * (a ^ α / a) = 2 * (coef c α * δ * (2 ^ α * a ^ α) * (δ ^ 2 / a)) by ring]

/-- The conditional upper bound is uniform over the entire first ball,
including the rim. The estimate is for 0 < δ ≤ 1, as in the small-area test. -/
theorem uniform_bound {a t δ c α : ℝ} (ha : 0 ≤ a) (ht : a = 1-t^2)
    (hd : 0 < δ) (hδ : δ ≤ 1) (hc : 0 ≤ c) (hα : 0 ≤ α) :
    conditional c α a t δ ≤ ENNReal.ofReal (coef c α * δ * (a+δ)^α * diskSq a δ) ∧
    ENNReal.ofReal (coef c α * δ * (a+δ)^α * diskSq a δ) ≤
      ENNReal.ofReal (ceiling c α * δ^(min 3 (α+2))) := by
  refine ⟨disk_bound ha ht hd hc hα, ENNReal.ofReal_le_ofReal ?_⟩
  have hn := ceiling_nonneg hc α
  rcases le_total a δ with h|h
  · exact (small_rim ha hd hc hα h).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hδ (min_le_right _ _)) hn)
  refine (large_rim (hd.trans_le h) hd hc hα h).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn
  rcases le_total 1 α with h₁|h₁
  · rw [min_eq_left (by linarith : (3:ℝ) ≤ α+2), show δ ^ (3:ℝ) = δ ^ (3:ℕ) by norm_cast]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one ha (by nlinarith [sq_nonneg t]) (sub_nonneg.mpr h₁))
  · rw [min_eq_right (by linarith : α+2 ≤ (3:ℝ)), show α+2 = 3+(α-1) by ring,
      Real.rpow_add hd, show δ ^ (3:ℝ) = δ ^ (3:ℕ) by norm_cast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hd h (sub_nonpos.mpr h₁)) (by positivity)

end UV.EditionArea

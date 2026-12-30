import UV.NeutralComparison

/-! Comparison of the regular half-line profile and the two-scale expression.
Taking y to be the smaller endpoint leaves room for the boundary barrier. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

def tag (t x y : ℝ) := min 1 ((x*y/t)^2)

theorem tag_nonneg (t x y : ℝ) : 0≤tag t x y :=
  le_min zero_le_one (sq_nonneg _)

theorem B_tag {t x y : ℝ} (ht : 0<t) (hx : 0<x) (hy : 0<y) :
    (base/4) * tag t x y ≤ B (z t x y) ∧ B (z t x y) ≤ 2*tag t x y := by
  obtain ⟨h₁,h₂⟩ := B_bounds (z_pos ht hx hy)
  have hz : z t x y ^ 2 = (x*y/t)^2 / 4 := by rw [z];ring
  rw [hz] at h₁ h₂
  constructor
  · rw [tag,show base/4=base*(1/4) by ring,mul_assoc]
    apply le_trans _ h₁
    apply mul_le_mul_of_nonneg_left _ base_pos.le
    have h := min_le_left (1:ℝ) ((x*y/t)^2)
    have h' := min_le_right (1:ℝ) ((x*y/t)^2)
    exact le_min (by linarith) (by linarith)
  apply h₂.trans
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (by nlinarith [sq_nonneg (x*y/t)])) (by norm_num)

def timeWindow := min (1/2) ((base/(8*A))^2)

theorem window_pos : 0<timeWindow :=
  lt_min (by norm_num) (sq_pos_of_pos (div_pos base_pos (mul_pos (by norm_num) A_pos)))

theorem window_lt {t : ℝ} (h : t≤timeWindow) : t<1 := (h.trans (min_le_left _ _)).trans_lt (by norm_num)

theorem small_constant {t : ℝ} (h : t≤timeWindow) : A*√t ≤ base/8 := by
  have ha := A_pos
  have hp := base_pos
  have hh := sqrt_le_sqrt (h.trans (min_le_right _ _))
  rw [sqrt_sq (by positivity),le_div_iff₀ (by positivity)] at hh
  linarith

theorem wall_small {t x y : ℝ} (ht : 0<t) (h : t≤timeWindow)
    (hx : x∈Ioc 0 (1/2)) (hy : 0<y) (hle : y≤x) :
    outer t y*x^2 ≤ G t x y*(base/8*tag t x y) := by
  have hx0 := hx.1
  have hk : x^2*y^2 ≤ tag t x y := by
    rw [tag,←mul_pow]
    have hx1 : x≤1 := by linarith [hx.2]
    have hm : x*y≤1 := mul_le_one₀ hx1 hy.le (hle.trans hx1)
    exact le_min (pow_le_one₀ (by positivity) hm)
      (pow_le_pow_left₀ (by positivity)
        (le_div_self (by positivity) ht (window_lt h).le) _)
  have hh : exp (-(1-y)^2/(8*t)) ≤ exp (-(x-y)^2/(4*t)) := by
    apply exp_le_exp.mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hle),hx.2]
  rw [outer,G]
  have hs := sqrt_pos.mpr ht
  have hA : A ≤ (base/8)/√t := (le_div_iff₀ hs).mpr (small_constant h)
  calc
    _ = exp (-(1-y)^2/(8*t)) * A * (x^2*y^2) := by ring
    _ ≤ exp (-(x-y)^2/(4*t)) * ((base/8)/√t) * tag t x y :=
      mul_le_mul (mul_le_mul hh hA A_pos.le (exp_pos _).le) hk (by positivity)
        (mul_nonneg (exp_pos _).le (A_pos.le.trans hA))
    _ = _ := by ring

end UV.NeutralGaussian

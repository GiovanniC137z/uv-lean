import UV.NeutralParabolic
import UV.NeutralBesselBounds
import UV.ChargedDepthPowers

/-! A uniform barrier at the outer Dirichlet endpoint. The constant is
chosen at the terminal time so that the correction is harmonic in space. -/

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

def A := tipCost (3/2) 32 1
def outer (T y : ℝ) := A * y^2 * exp (-(1-y)^2/(8*T))

theorem A_pos : 0<A := by unfold A tipCost; positivity

theorem outer_pos {y : ℝ} (hy : 0<y) (T : ℝ) : 0<outer T y :=
  mul_pos (mul_pos A_pos (sq_pos_of_pos hy)) (exp_pos _)

theorem time_factor {t : ℝ} (ht : t∈J) :
    exp (-1/(32*t))/(t^2*√t) ≤ A := by
  have h := optimize (show (0:ℝ)<3/2 by norm_num) (show (0:ℝ)<32 by norm_num)
    zero_lt_one ht.1 (show 0<1 by decide)
  rw [one_rpow,one_pow,mul_one,pow_one,←rpow_mul_natCast ht.1.le] at h
  rw [show -(3/2:ℝ)*(↑(2:ℕ):ℝ)= -(↑(3:ℕ):ℝ) by push_cast;ring,
    rpow_neg ht.1.le,rpow_natCast,inv_mul_eq_div] at h
  have hx : t≤√t := by
    have he : t^2≤t := by nlinarith [ht.1,ht.2]
    simpa only [sqrt_sq ht.1.le] using sqrt_le_sqrt he
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_left (exp_nonneg _) (pow_pos ht.1 3)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

theorem boundary {t T y : ℝ} (ht : t∈Ioc 0 T) (hT : T≤1) (hy : y∈Ioc 0 (1/2)) :
    P t 1 y ≤ outer T y := by
  have ht0 := ht.1
  have hT0 := ht.1.trans_le ht.2
  have hq := z_pos ht0 zero_lt_one hy.1
  have hB := (B_bounds hq).2.trans (mul_le_mul_of_nonneg_left
    (min_le_right _ _) (show (0:ℝ)≤2 by norm_num))
  have hZ : B (z t 1 y) ≤ y^2/t^2 := hB.trans (by
    rw [z,one_mul,div_pow,mul_pow]
    field_simp
    nlinarith [sq_nonneg y])
  have he : exp (-(1-y)^2/(4*t)) ≤ exp (-(1-y)^2/(8*T))*exp (-1/(32*t)) := by
    rw [←exp_add,exp_le_exp]
    have h₁ : (1-y)^2/(8*T)≤(1-y)^2/(8*t) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2])
    have h₂ : 1/(32*t) ≤ (1-y)^2/(8*t) := by
      field_simp
      nlinarith [hy.2]
    linarith only [h₁,h₂,show -(1-y)^2/(4*t)= -2*((1-y)^2/(8*t)) by ring,
      show -(1-y)^2/(8*T)= -((1-y)^2/(8*T)) by ring,show (-1:ℝ)/(32*t)= -(1/(32*t)) by ring]
  refine (mul_le_mul_of_nonneg_left hZ (G_pos ht0 _ _).le).trans ?_
  unfold G outer
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (sqrt_nonneg _)) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (time_factor ⟨ht.1,ht.2.trans hT⟩) (sq_nonneg y)) (exp_nonneg _))
  exact le_of_eq (by ring)

end UV.NeutralGaussian

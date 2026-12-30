import UV.AngularMultiplicity
import UV.ContinueCollarAngular
import UV.ChargedDepthPowers

/-! The positive Gaussian tail has no artificial zero-mode term.
We keep the exponential at the smallest allowed charge. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

open private UV.ContinueCollarAngular.gaussian_nat_bound from UV.ContinueCollarAngular

def mass (a : ℝ) (k : ℕ) := exp (-a*((k:ℝ)+1)^2)

theorem tail_bound {a : ℝ} (ha : 0<a) :
    Summable (mass a) ∧ (∑' k,mass a k) ≤ √(π/a)/2 := by
  obtain ⟨hs,h⟩ := UV.ContinueCollarAngular.gaussian_nat_bound ha
  have hc : (fun k : ℕ => exp (-a*((k+1:ℕ):ℝ)^2)) = mass a := by
    funext k
    simp only [Nat.cast_add,Nat.cast_one,mass]
  rw [hs.tsum_eq_zero_add,hc] at h
  norm_num at h
  exact ⟨hc ▸ (summable_nat_add_iff 1).mpr hs,h⟩

def decay (t r : ℝ) := t/(1024*r^8)

theorem gaussian_bound {t r : ℝ} (ht : 0<t) (hr : 0<r) :
    Summable (mass (decay t r)) ∧ (∑' k,mass (decay t r) k) ≤ 32*r^4/√t := by
  have ha : 0<decay t r := by unfold decay;positivity
  obtain ⟨hs,h⟩ := tail_bound ha
  refine ⟨hs,h.trans ?_⟩
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,sq_sqrt (by positivity),sq_sqrt ht.le,decay]
  field_simp
  nlinarith [Real.pi_lt_four]

theorem decay_split {t r : ℝ} (ht : 0<t) (hr : 0<r) (k : ℕ) :
    exp (-(t*((k:ℝ)+1)^2)/(512*r^8)) ≤ exp (-decay t r)*mass (decay t r) k := by
  rw [mass,←exp_add,exp_le_exp,decay]
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)]

def geom (k : ℕ) := exp (-1/16) ^ k

theorem geom_sum : Summable geom :=
  summable_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.mpr (by norm_num))

theorem geom_split {r : ℝ} (hr : r∈R) (k : ℕ) :
    exp (-((k:ℝ)+1)/(16*r^3)) ≤ exp (-1/(16*r^3))*geom k := by
  have hr0 := hr.1
  rw [geom,←exp_nat_mul,←exp_add,exp_le_exp]
  have h : r^3≤1 := pow_le_one₀ hr0.le hr.2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k)]

def tip (P : ℝ) := tipCost ((P+1)/2) 16 3

theorem tip_pos {P : ℝ} (hp : 0≤P) : 0<tip P := by
  unfold tip tipCost
  positivity

theorem tip_bound {r P : ℝ} (hr : r∈R) (hp : 0≤P) :
    r^(-P)*exp (-1/(16*r^3)) ≤ tip P := by
  have h := optimize (show 0<(P+1)/2 by positivity) (show (0:ℝ)<16 by norm_num)
    zero_lt_one hr.1 (show 0<3 by decide)
  rw [one_rpow,one_pow,mul_one,←rpow_mul_natCast hr.1.le] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by push_cast;linarith)) (exp_nonneg _)) h

end UV.AngularWord

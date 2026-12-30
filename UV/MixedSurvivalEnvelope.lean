import UV.NeutralCompareCharge

/-! Two exponential scales uniformly over the nonzero integer charges. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.MixedReturn

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

open UV.ChargedBridge UV.NeutralGaussian
variable {j : AngularCharge} (b : ChargedBasis j) {u v x : ℝ}

def env (u x : ℝ) := exp (-u/(1024*x^8))+exp (-1/(32*x^3))

theorem env_pos (u x : ℝ) : 0<env u x := add_pos (exp_pos _) (exp_pos _)

theorem charge_one (j : AngularCharge) : 1≤|((j:ℤ):ℝ)| := by
  have h : (1:ℤ)≤|(j:ℤ)| := by
    have hh := abs_pos.mpr j.property
    omega
  exact_mod_cast h

theorem survival_env {s : ℝ} (hs : 0<s) (hx : x∈J) (hu : u ≤ 2*s) :
    survival (data b) s x ≤ exp (-u/(512*x^8))+exp (-1/(16*x^3)) := by
  have h1 := charge_one j
  have hx0 := hx.1
  apply (both b hs hx).2.trans
  apply add_le_add
  · apply exp_le_exp.mpr
    have h2 : 1≤((j:ℤ):ℝ)^2 := by
      rw [←sq_abs]
      exact one_le_pow₀ h1
    field_simp
    linarith [le_mul_of_one_le_right hs.le h2]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h1) (by positivity))

theorem survival_env_one {s : ℝ} (hs : 0<s) (hx : x∈J) (hu : u ≤ 2*s) :
    survival (data b) s x ≤ env u x ^ 2 := by
  let a := exp (-u/(1024*x^8))
  let d := exp (-1/(32*x^3))
  apply (survival_env b hs hx hu).trans
  have h1 : exp (-u/(512*x^8)) = a^2 := by unfold a; rw [sq,←exp_add];congr 1; ring
  have h2 : exp (-1/(16*x^3)) = d^2 := by unfold d; rw [sq,←exp_add];congr 1; ring
  rw [h1,h2]
  change a^2+d^2 ≤ (a+d)^2
  nlinarith only [show 0<a*d by unfold a d; positivity]

theorem survival_env_lin {s : ℝ} (hs : 0<s) (hx : x∈J) (hu : u ≤ 2*s) :
    survival (data b) s x ≤ env u x := by
  by_cases h : 1≤env u x
  · exact (both b hs hx).1.trans h
  exact (survival_env_one b hs hx hu).trans (pow_le_of_le_one (env_pos _ _).le (not_le.mp h).le (by decide))

theorem exp_one {s : ℝ} (hs : 0<s) :
    exp (-1/s) ≤ s := by
  rw [neg_div,one_div,exp_neg]
  apply inv_le_of_inv_le₀ hs
  exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)

theorem env_small_tip (hx : x∈J) (h : x^4 ≤ 2*u) :
    env u x ≤ 6144*x^4 := by
  have hx0 := hx.1
  have h1 : exp (-u/(1024*x^8)) ≤ 2048*x^4 := by
    apply le_trans _ (exp_one (by positivity))
    apply exp_le_exp.mpr
    field_simp
    linarith
  have h2 : exp (-1/(32*x^3)) ≤ 4096*x^4 := by
    have hh := pow_le_pow_left₀ (exp_pos _).le (exp_one (show 0<64*x^3 by positivity)) 2
    rw [←exp_nat_mul,show (↑(2:ℕ):ℝ)*(-1/(64*x^3))= -1/(32*x^3) by push_cast;ring] at hh
    exact hh.trans (by nlinarith [pow_le_pow_of_le_one hx0.le hx.2 (by decide : 4≤6)])
  unfold env
  linarith

end UV.MixedReturn

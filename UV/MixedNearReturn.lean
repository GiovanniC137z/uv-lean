import UV.MixedBand

/-! Uniform lower recovery on the thin charged band. -/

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

open UV.AngularWord
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

def nearConst := lower*exp (-4)/4

theorem nearConst_pos : 0<nearConst := by
  have := lower_pos
  unfold nearConst
  positivity

theorem from_band {y : ℝ} (hx : 0<x) (h : 64*u≤x^2)
    (hy : y∈band x (16*u)) : x/2≤y ∧ y≤2*x := by
  have hd : (y-x)^2 ≤ (x/2)^2 := by
    change (y-x)^2≤_ at hy
    linarith
  rw [sq_le_sq,abs_of_pos (by positivity : 0<x/2),abs_le] at hd
  constructor <;> linarith [hd.1,hd.2]

theorem near_tag {y : ℝ} (hu : 0<u) (hv : 0<v) (hx : 0<x) (hy : x/2≤y) :
    ret (u+v) x/4 ≤ tag v y x := by
  unfold ret tag
  apply le_min
  · linarith [min_le_left (1:ℝ) (x^4/(u+v)^2)]
  apply le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0:ℝ)≤4))
  rw [show x^4/(u+v)^2/4 = (x/2*x/(u+v))^2 by field_simp;ring]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div₀ (mul_nonneg (by linarith : 0≤y) hx.le) (mul_le_mul_of_nonneg_right hy hx.le) hv (by linarith)) 2

theorem near_point (S : NormalWordSpectra) (hu : 0<u) (hv : 0<v) (h : u≤v)
    (hw : v≤timeWindow) (hx : x∈Ioc 0 (1/4)) (hc : 64*u≤x^2)
    {y : ℝ} (hy : y∈band x (16*u)) :
    nearConst/√(u+v)*ret (u+v) x ≤ S.neutralData.heatKernel v y x := by
  have hy' := from_band hx.1 hc hy
  have hn := neutral_gaussian_lower S hv hw
    (show y∈Ioc (0:ℝ) (1/2) from ⟨by linarith [hx.1,hy'.1],by linarith [hx.2,hy'.2]⟩)
    (show x∈Ioc (0:ℝ) (1/2) from ⟨hx.1,by linarith [hx.2]⟩)
  rw [neutral_eq] at hn
  have hg : exp (-4)/√(u+v) ≤ G v y x := by
    unfold G
    refine div_le_div₀ (exp_pos _).le ?_ (sqrt_pos.mpr hv) (sqrt_le_sqrt (by linarith))
    apply exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    change (y-x)^2≤_ at hy
    linarith
  have hp := lower_pos
  have hr := ret_pos (add_pos hu hv) hx.1
  apply le_trans _ hn
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hg hp.le)
    (near_tag hu hv hx.1 hy'.1) (by positivity) (mul_pos hp (G_pos hv _ _)).le)
  exact le_of_eq (by unfold nearConst;ring)

end UV.MixedReturn

import UV.AxialInverseTrace
import UV.ZeroLaplaceMass
import UV.RadialSingletLattice

/-! Integrate the exact diagonal price by parts before rescaling the singular sector. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}


def weight (v : ℝ) := (1+3*v)^(-2/3:ℝ)
def sweep (d v : ℝ) := -(1/2)*drop d v*weight v
def debt (d v : ℝ) := |d| * (drop d v*weight v)

theorem sweep_deriv (d : ℝ) (hv : 0 ≤ v) :
    HasDerivAt (sweep d) (price d v + debt d v) v := by
  have h := ((hasDerivAt_id' v).const_mul (-(2 * |d|))).exp
  have q := (((hasDerivAt_id' v).const_mul 3).const_add 1).rpow_const
    (p:=(-2/3:ℝ)) (Or.inl (by dsimp;positivity))
  convert (h.const_mul (-(1/2))).mul q using 1
  dsimp [sweep,price,debt,drop,weight,tail]
  rw [show (-2/3-1:ℝ)=-5/3 by norm_num]
  ring

theorem sweep_zero (d : ℝ) : Tendsto (sweep d) atTop (𝓝 0) := by
  unfold sweep
  have h : Tendsto (fun v : ℝ => 1+3*v) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
  have hw : Tendsto weight atTop (𝓝 0) := by
    unfold weight
    simpa [neg_div,Function.comp_def] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp h
  by_cases hd : d=0
  · simpa [drop,hd] using hw.const_mul (-(1/2:ℝ))
  have he : Tendsto (drop d) atTop (𝓝 0) := by
    unfold drop
    simpa [neg_mul,Function.comp_def] using tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * |d|))
  simpa using (he.const_mul (-(1/2:ℝ))).mul hw

theorem sweep_price (d : ℝ) :
    (∫ v in Ioi (0:ℝ), price d v)+(∫ v in Ioi (0:ℝ), debt d v)=1/2 := by
  have hd : ∀ v ∈ Ici (0:ℝ),HasDerivAt (sweep d) (price d v + debt d v) v :=
    fun _ hv => sweep_deriv d hv
  have hp : ∀ v ∈ Ioi (0:ℝ),0≤price d v + debt d v := by
    intro v hv
    refine add_nonneg (price_nn d hv) ?_
    change 0<v at hv
    unfold debt weight drop
    positivity
  have hi : IntegrableOn (debt d) (Ioi 0) := by
    have h := (integrableOn_Ioi_deriv_of_nonneg' hd hp (sweep_zero d)).sub (price_int d)
    simpa [Pi.sub_def] using h
  rw [← integral_add (price_int d) hi, integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (sweep_zero d)]
  norm_num [sweep,drop,weight]

theorem F_zero : F 0 = 1/10 := by
  have h := sweep_price 0
  simp [debt] at h
  rw [F,h]
  norm_num

theorem loss (d : ℝ) :
    F 0-F d = (|d| /5) * ∫ v in Ioi (0:ℝ), drop d v*weight v := by
  have h := sweep_price d
  unfold debt at h
  rw [integral_const_mul] at h
  rw [F_zero,F]
  linarith

end UV.AxialGreen

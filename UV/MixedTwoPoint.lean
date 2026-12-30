import UV.MixedTraceLower

/-! Identify the two orders of the exceptional visit with the cyclic trace for the actual spectral data. -/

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

variable (S : NormalWordSpectra) {p q a P : ℝ}

def term (p q : ℝ) (i k : ℤ) (u v : ℝ) :=
  ∫⁻ z,radialHeatWordIntegrand S ![p,q] ![i,k] ![u,v] z ∂cube 2

theorem two_cube (f : (Fin 2 → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f z ∂cube 2) = ∫⁻ x, ∫⁻ y,f ![x,y] ∂μ ∂μ := by
  rw [prepend_integral _ hf]
  apply lintegral_congr
  intro x
  have hm : Measurable (fun y : Fin 1 → ℝ => f (prepend x y)) :=
    by
      simp_rw [←prepend_eq]
      exact hf.comp ((MeasurableEquiv.measurable _).comp (measurable_const.prodMk measurable_id))
  rw [prepend_integral _ hm]
  apply lintegral_congr
  intro y
  rw [empty_integral]
  apply congrArg f
  funext i
  fin_cases i <;> rfl

theorem term_eq (p q : ℝ) (i k : ℤ) (u v : ℝ) :
    term S p q i k u v = ∫⁻ x, ∫⁻ y,weight p x * weight q y *
      (ENNReal.ofReal (modeHeatKernel S i u x y) * ENNReal.ofReal (modeHeatKernel S k v y x)) ∂μ ∂μ := by
  have hf : Measurable (radialHeatWordIntegrand S ![p,q] ![i,k] ![u,v]) := ((radialHeatWordIntegrand_measurable S ![p,q] ![i,k]).comp
    (f:=fun z => (![u,v],z)) (measurable_const.prodMk measurable_id))
  rw [term,two_cube _ hf]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  simp only [radialHeatWordIntegrand,radialWordWeight, Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl

theorem term_swap (p q : ℝ) (i k : ℤ) (u v : ℝ) :
    term S p q i k u v = term S q p k i v u := by
  have hm : Measurable (Function.uncurry (fun x y => weight p x*weight q y *
      (ENNReal.ofReal (modeHeatKernel S i u x y) * ENNReal.ofReal (modeHeatKernel S k v y x)))) :=
    (((weight_meas p).comp measurable_fst).mul ((weight_meas q).comp measurable_snd)).mul
      (((modeHeatKernel_measurable S i).comp (f:=fun z : ℝ×ℝ => (u,z))
        (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul
        ((modeHeatKernel_measurable S k).comp (f:=fun z : ℝ×ℝ => (v,z.2,z.1))
        (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).ennreal_ofReal)
  rw [term_eq,term_eq,lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  ac_rfl

theorem term_W (p q : ℝ) (i : AngularCharge) (u v : ℝ) :
    ∃ b : ChargedBasis i,term S p q i 0 u v = W b S p q u v := by
  obtain ⟨b,hb⟩ := from_spectra S i.property
  refine ⟨b,?_⟩
  simp only [term_eq,hb,neutral_eq]
  rfl

end UV.MixedReturn

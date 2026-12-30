import UV.MixedReturnUniform
import UV.AngularWedge

/-! A second moment and a lower bound on mass give a quantitative band estimate. -/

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

def band (x t : ℝ) := { y : ℝ | (y-x)^2≤t }

theorem band_meas (x t : ℝ) : MeasurableSet (band x t) :=
  measurableSet_le (by fun_prop) measurable_const

theorem band_mass {f : ℝ → ℝ≥0∞} (hf : Measurable f) {t L B : ℝ}
    (ht : 0<t) (hl : 0<L) (hb : 0≤B)
    (h : ENNReal.ofReal (L+B/t) ≤ ∫⁻ y, f y ∂μ)
    (hm : (∫⁻ y, distSq x y*f y ∂μ) ≤ ENNReal.ofReal B) :
    ENNReal.ofReal L ≤ ∫⁻ y in band x t, f y ∂μ := by
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r:=B/t))
  rw [←ENNReal.ofReal_add hl.le (by positivity)]
  apply h.trans
  calc
    _ ≤ ∫⁻ y, (band x t).indicator f y + ENNReal.ofReal (t⁻¹)*(distSq x y*f y) ∂μ := by
      apply lintegral_mono
      intro y
      dsimp only
      by_cases hy : y∈band x t
      · rw [indicator_of_mem hy]
        exact le_add_right le_rfl
      rw [indicator_of_notMem hy,zero_add,←mul_assoc]
      apply le_mul_of_one_le_left'
      simp only [band,mem_setOf_eq,not_le] at hy
      rw [distSq,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_inv_mul₀ ht).mpr hy.le)
    _ ≤ _ := by
      rw [lintegral_add_left (hf.indicator (band_meas _ _)),lintegral_indicator (band_meas _ _),
        lintegral_const_mul _ ((distSq_meas _).mul hf),div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity : 0≤t⁻¹)]
      exact add_le_add le_rfl (mul_le_mul' le_rfl hm)

theorem short_charged (hu : 0<u) (hx : x∈Ioc 0 (1/2))
    (hl : u*loss j x ≤ 1/4) :
    ENNReal.ofReal (1/2) ≤ ∫⁻ y in band x (16*u),heat (data b) u x y ∂μ := by
  have hx1 : x∈J := ⟨hx.1,by linarith [hx.2]⟩
  refine band_mass (heat_meas₂ _ _ measurable_const measurable_id)
    (by positivity) (by norm_num) (by positivity : 0≤2*u) ?_ (heat_dist_sq b hu hx1)
  have hf := interval_int (row_cont (data b) hu x)
  have hp : 0 ≤ᵐ[μ] (data b).heatKernel u x :=
    ae_interval.mono fun z hz => (data b).heatKernel_nonnegative hu x hx1 z hz
  simp only [heat,id_eq,←ofReal_integral_eq_lintegral_ofReal hf hp]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (row_lower b hu hx)
  rw [show 2*u/(16*u)=(1:ℝ)/8 by field_simp;ring]
  linarith

theorem long_charged (hu : 0<u) (hv : 0<v) (hx : x∈Ioc 0 (1/2))
    (hl : (u+v)*loss j x ≤ 1/4) (hc : 512*(u+v)≤x^2) :
    ENNReal.ofReal (1/(64*√(u+v))) ≤ ∫⁻ y in band x (x^2),
      heat (data b) u x y*heat (data b) v y x ∂μ := by
  have hx1 : x∈J := ⟨hx.1,by linarith [hx.2]⟩
  have hx0 := hx.1
  refine band_mass ((heat_meas₂ _ _ measurable_const measurable_id).mul
    (heat_meas₂ _ _ measurable_id measurable_const)) (by positivity) (by positivity)
    (by positivity) ?_ (split_moment b hu hv hx1)
  simp only [id_eq]
  rw [convolution _ hu hv hx1 hx1,heat]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (diagonal_lower b (add_pos hu hv) hx hl)
  field_simp
  rw [sq_sqrt (by positivity)]
  linarith only [hc]

end UV.MixedReturn

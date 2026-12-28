import UV.OpticalEndpointCircleRead
import UV.OpticalEndpointCircleDisintegration
import Mathlib.Analysis.Fourier.AddCircle

/-! Variance two per unit angular clock time. Rotation by the real increment is taken modulo 2π, with normalized Haar initial measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real UV.OpticalPairVolume

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

abbrev Angle := AddCircle (2*π)
scoped instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
abbrev haar : Measure Angle := AddCircle.haarAddCircle

def stretch (c : ℝ) (z : Noise) : Curve := √(2*c) • path z
def stamp (c t : ℝ) : unitInterval := projIcc 0 1 zero_le_one (t/c)
def unit (c : ℝ) (u : unitInterval) := √(2*c) • bar u
def spot (c : ℝ) (t : ℝ) := unit c (stamp c t)

theorem stamp_m : Measurable (Function.uncurry stamp) :=
  continuous_projIcc.measurable.comp (measurable_snd.div measurable_fst)
theorem stamp_c (c : ℝ) : Continuous (stamp c) :=
  continuous_projIcc.comp (continuous_id.div_const _)
theorem stamp_value {c t : ℝ} (hc : 0<c) (ht : t ∈ Icc (0:ℝ) c) :
    (stamp c t:ℝ)=t/c := by
  exact congrArg Subtype.val (projIcc_of_mem _ (show t/c∈Icc (0:ℝ) 1 from
    ⟨div_nonneg ht.1 hc.le,(div_le_one hc).mpr ht.2⟩))

theorem stretch_m : Measurable (Function.uncurry stretch) :=
  (measurable_const.mul measurable_fst).sqrt.smul (path_measurable.comp measurable_snd)
theorem stretch_read (c : ℝ) (u : unitInterval) :
    ∀ᵐ z ∂noise,stretch c z u=z (unit c u) := by
  filter_upwards [point u,linear_two √(2*c) 0 (bar u) 0] with z h hz
  simpa [stretch,unit,h] using hz.symm

theorem unit_pair {c : ℝ} (hc : 0≤c) (u v : unitInterval) :
    inner ℝ (unit c u) (unit c v)=2*c*min (u:ℝ) (v:ℝ) := by
  rw [unit,unit,real_inner_smul_left,real_inner_smul_right,
    overlap u.property.1 v.property.1,←mul_assoc,Real.mul_self_sqrt (by positivity)]

theorem spot_pair {c s t : ℝ} (hc : 0<c) (hs : s∈Icc (0:ℝ) c) (ht : t∈Icc (0:ℝ) c) :
    inner ℝ (spot c s) (spot c t)=2*min s t := by
  rw [spot,spot,unit_pair hc.le,stamp_value hc hs,stamp_value hc ht]
  rcases le_total s t with h|h
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hc.le)]
    field_simp
  · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hc.le)]
    field_simp

theorem spot_diff {c s t : ℝ} (hc : 0<c) (hs : s∈Icc (0:ℝ) c) (ht : t∈Icc (0:ℝ) c) (h : s≤t) :
    ‖spot c t-spot c s‖^2=2*(t-s) := by
  rw [norm_sub_sq_real,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
    spot_pair hc hs hs,spot_pair hc ht ht,spot_pair hc ht hs,min_self,min_self,min_eq_right h]
  ring

theorem character (j : ℤ) (x y : Angle) :
    fourier j (x+y)=fourier j x*fourier j y := by
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem real_character (j : ℤ) (u : ℝ) :
    fourier j (u:Angle)=Complex.exp (((j:ℝ)*u:ℝ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem heat (j : ℤ) {c s t : ℝ} (hc : 0<c)
    (hs : s∈Icc (0:ℝ) c) (ht : t∈Icc (0:ℝ) c) (h : s≤t) :
    (∫ z, fourier j ((stretch c z (stamp c t)-stretch c z (stamp c s) : ℝ):Angle) ∂noise)
      = (Real.exp (-((j:ℝ)^2*(t-s))):ℂ) := by
  let v := spot c t-spot c s
  have e : (∫ z, fourier j ((stretch c z (stamp c t)-stretch c z (stamp c s) : ℝ):Angle) ∂noise)
      = charFun (noise.map (fun z=>z v)) (j:ℝ) := by
    rw [charFun_apply_real,integral_map ((measurable_pi_apply v).aemeasurable :
      AEMeasurable (fun z : Noise=>z v) noise) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [stretch_read c (stamp c t),stretch_read c (stamp c s),
      sub_eval (spot c t) (spot c s)] with z hx hy hz
    rw [real_character,hx,hy,Complex.ofReal_mul]
    unfold v
    rw [hz]
    rfl
  have vv : ‖v‖^2=2*(t-s) := spot_diff hc hs ht h
  rw [e,scalar,charFun_gaussianReal,Complex.ofReal_exp]
  simp only [NNReal.coe_mk,vv]
  congr 1
  push_cast
  ring

end CircleClock

end UV.OpticalMoment

import UV.RelativisticFlightDensity

/-! Nonnegative change of variables h=v⁻². The h⁻³ᐟ² weight and the massive survival law arise together. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def lapse (v:ℝ):=v⁻¹^2
theorem lapse_pos {v:ℝ} (a:0<v):0<lapse v:=by unfold lapse;positivity
theorem lapse_image:lapse '' (Ioi 0)=Ioi 0:=by
  ext h
  constructor
  · rintro ⟨v,a,rfl⟩;exact lapse_pos a
  intro a
  have b:0<h:=a
  exact ⟨(√h)⁻¹,by simp [b],by rw [lapse,inv_inv,sq_sqrt b.le]⟩
theorem lapse_inj:InjOn lapse (Ioi 0):=by
  intro v hv u hu a
  have b:0<v:=hv
  have c:0<u:=hu
  have f:=congrArg Real.sqrt a
  rw [lapse,lapse,sqrt_sq (by positivity),sqrt_sq (by positivity)] at f
  exact inv_injective f

theorem lapse_deriv (v:ℝ) (h:v∈Ioi 0):
    HasDerivWithinAt lapse (-2/v^3) (Ioi 0) v:=by
  have b:0<v:=h
  have k:=((hasDerivAt_id' v).inv b.ne').pow 2
  refine HasDerivAt.hasDerivWithinAt ?_
  convert k using 1
  norm_num
  field_simp

def subWeight (m h:ℝ):=exp (-(m^2*h))/(2*√π*(√h)^3)
theorem subWeight_m (m:ℝ):Measurable (subWeight m):=by unfold subWeight;fun_prop
theorem subWeight_nn (m h:ℝ):0≤subWeight m h:=by unfold subWeight;positivity
theorem lapse_speed (m:ℝ) {v:ℝ} (a:0<v):
    |(-2:ℝ)/v^3| *subWeight m (lapse v)=speed m v:=by
  rw [abs_div,abs_neg,abs_of_pos zero_lt_two,abs_of_pos (by positivity),subWeight,lapse,
    sqrt_sq (by positivity),speed,survival,div_pow,div_eq_mul_inv (m^2),inv_pow]
  field_simp

theorem lapse_mass (m:ℝ) (f:ℝ→ℝ≥0∞):
    (∫⁻ h in Ioi 0,ENNReal.ofReal (subWeight m h)*f h)=
      ∫⁻ v in Ioi 0,ENNReal.ofReal (speed m v)*f (lapse v):=by
  have r:=lintegral_image_eq_lintegral_abs_deriv_mul (f':=fun v=> -2/v^3)
    measurableSet_Ioi lapse_deriv lapse_inj (fun h=>ENNReal.ofReal (subWeight m h)*f h)
  rw [lapse_image] at r
  refine r.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v a
  rw [←mul_assoc,←ENNReal.ofReal_mul (abs_nonneg _),lapse_speed m a]


end UV.Flight

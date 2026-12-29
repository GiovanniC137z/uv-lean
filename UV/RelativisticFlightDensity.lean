import UV.RelativisticFlightCurrent
import UV.ClosedReturnLiftedHeat

/-! The marked speed law pushes forward to the full three-dimensional heat mixture on the cover. This calculation fixes the Jacobian before imposing any spatial periods. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def gaussian (h:ℝ) (z:S):=ENNReal.ofReal (twoBandDisplacementDensity (√h) z)
theorem gaussian_m {Y:Type} [MeasurableSpace Y] {h:Y→ℝ} {z:Y→S} (a:Measurable h) (b:Measurable z):
    Measurable (fun y=>gaussian (h y) (z y)):=by
  unfold gaussian twoBandDisplacementDensity
  fun_prop

theorem gaussian_scale {v:ℝ} (a:0<v) (z:S):
    gaussian (v⁻¹^2) z=ENNReal.ofReal (v^3)*gaussian 1 (v • z):=by
  have l:=UV.ClosedReturn.rescaled_lift_density (κ:=1) (r:=v⁻¹^2) zero_lt_one
    (by positivity) (v • z)
  rw [one_mul,sqrt_one,sqrt_sq (by positivity),inv_smul_smul₀ a.ne',inv_pow] at l
  rw [gaussian,gaussian,sqrt_one,sqrt_sq (by positivity),
    ←ENNReal.ofReal_mul (by positivity),←l,mul_inv_cancel_left₀ (by positivity)]

theorem scaled_heat {f:S→ℝ≥0∞} (b:Measurable f) {v:ℝ} (a:0<v):
    (∫⁻ z,gaussian (v⁻¹^2) z*f z)=(∫⁻ z,f (shift (v,z)) ∂heat):=by
  let g:=fun z:S=>gaussian 1 (v • z)*f z
  have h:Measurable g:=(gaussian_m (h:=fun _=>1) measurable_const
    (measurable_const.smul measurable_id)).mul b
  have t:Measurable (fun z:S=>v⁻¹ • z):=measurable_const.smul measurable_id
  have m:=lintegral_map (μ:=volume) h t
  rw [Measure.map_addHaar_smul volume (inv_ne_zero a.ne'),lintegral_smul_measure,smul_eq_mul,
    show Module.finrank ℝ S=3 by simp [Spatial],inv_pow,inv_inv,abs_of_pos (by positivity)] at m
  simp_rw [gaussian_scale a,mul_assoc]
  rw [lintegral_const_mul _ h,m,heat]
  change _=∫⁻ z,(f ∘ (fun x=>v⁻¹ • x)) z ∂_
  rw [lintegral_withDensity_eq_lintegral_mul _ heat_m (b.comp t)]
  simp only [g,Pi.mul_apply,smul_inv_smul₀ a.ne',gaussian,sqrt_one,Function.comp_def]


end UV.Flight

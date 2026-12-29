import UV.RelativisticFlightLapse

/-! The jump intensity is exactly the density in the manuscript, tested against every nonnegative Borel function. The integration is over the spatial cover, before reduction modulo the torus. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def density (m:ℝ) (z:S):=∫⁻ h in Ioi 0,ENNReal.ofReal (subWeight m h)*gaussian h z
def levy (m:ℝ):Measure S:=volume.withDensity (density m)
theorem density_m (m:ℝ):Measurable (density m):=by
  exact Measurable.lintegral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))
    (f:=fun x:S × ℝ=>ENNReal.ofReal (subWeight m x.2)*gaussian x.2 x.1)
    (((subWeight_m m).comp measurable_snd).ennreal_ofReal.mul
      (gaussian_m measurable_snd measurable_fst))

theorem jump_integral (m:ℝ) {f:S→ℝ≥0∞} (b:Measurable f):
    (∫⁻ z,f z ∂levy m)=(∫⁻ x,f (shift x) ∂leaps m):=by
  let g (h:ℝ) (z:S):=ENNReal.ofReal (subWeight m h)*gaussian h z
  have e (z:S):Measurable (fun h=>g h z):=(subWeight_m m).ennreal_ofReal.mul
    (gaussian_m measurable_id measurable_const)
  have a:Measurable (fun x:S × ℝ=>g x.2 x.1*f x.1):=
    ((((subWeight_m m).comp measurable_snd).ennreal_ofReal.mul
      (gaussian_m measurable_snd measurable_fst))).mul (b.comp measurable_fst)
  have r (z:S):density m z*f z=∫⁻ h in Ioi 0,g h z*f z:=(lintegral_mul_const _ (e z)).symm
  rw [levy,lintegral_withDensity_eq_lintegral_mul _ (density_m _) b]
  simp_rw [Pi.mul_apply,r]
  have k:Measurable (fun x=>f (shift x)):=b.comp shift_m
  rw [lintegral_lintegral_swap a.aemeasurable,leaps,lintegral_prod _ k.aemeasurable]
  simp only [g,mul_assoc]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lapse_mass,speeds,lintegral_withDensity_eq_lintegral_mul _ (speed_m m).ennreal_ofReal
    (Measurable.lintegral_prod_right' (ν:=heat) k)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v a
  rw [Pi.mul_apply,lapse,scaled_heat b a]


end UV.Flight

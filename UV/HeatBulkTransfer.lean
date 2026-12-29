import UV.HeatBulkGuard
import UV.HeatBulkPiece

/-! Integrating the sampled massless weight over four-dimensional momentum. The constant depends on a alone. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open UV.OpticalMoment.Model.Tower
namespace Lattice

def coeff:ℝ:=1/(2*π)^4
theorem coeff_pos:0<coeff:=by unfold coeff;positivity

def bill (a:ℝ):= (6:ℕ).factorial*Real.exp (2*a)/(2*a)^6
def weight (a:ℝ) (q:V):=coeff*(Real.exp (-a*‖q‖)^2*‖q‖⁻¹^2)
theorem bill_nn (a:ℝ):0≤bill a:=by unfold bill;positivity
theorem weight_nn (a:ℝ) (q:V):0≤weight a q:=by unfold weight coeff;positivity
theorem heat_guard {a:ℝ} (ha:0<a) (q:V):
    Real.exp (-a*‖q‖)^2≤bill a * shell q:=by
  have h:=Real.pow_div_factorial_le_exp (2*a*(1+‖q‖)) (by positivity) 6
  rw [mul_pow,div_le_iff₀ (by positivity)] at h
  rw [bill,shell,div_mul_div_comm,mul_one,le_div_iff₀ (by positivity)]
  have t:=mul_le_mul_of_nonneg_left h (sq_nonneg (Real.exp (-a*‖q‖)))
  refine t.trans_eq ?_
  rw [sq,←Real.exp_add,←mul_assoc,←Real.exp_add,show -a*‖q‖+ -a*‖q‖+2*a*(1+‖q‖)=2*a by ring,mul_comm]

theorem weight_guard {a:ℝ} (ha:0<a) (q:V):
    weight a q≤(coeff*bill a)*guard q:=by
  rw [weight,guard,mul_assoc coeff (bill a),←mul_assoc (bill a)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (heat_guard ha q)
    (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) (by unfold bill shell;positivity)) coeff_pos.le

variable {R a:ℝ} (hR:1≤R) (ha:0<a)
def uniform (a:ℝ):=∫ q:V,coeff*bill a*(390625*guard q)
theorem uniform_nn:0≤uniform a:=by
  exact integral_nonneg fun x=>mul_nonneg (mul_nonneg coeff_pos.le (bill_nn _))
    (mul_nonneg (by norm_num) (guard_pos _).le)

include hR ha in
theorem estimate:
    Integrable (fun q:V=>weight a (snap R q)) ∧
    (∫ q:V,weight a (snap R q))≤uniform a:=by
  have i:Integrable (fun q:V=>coeff*bill a*(390625*guard q)):=
    (guard_int.const_mul 390625).const_mul _
  have b:∀ᵐ q:V,‖weight a (snap R q)‖≤coeff*bill a*(390625*guard q):=by
    filter_upwards [no_zero] with q hq
    rw [Real.norm_of_nonneg (weight_nn ..)]
    exact (weight_guard ha _).trans (mul_le_mul_of_nonneg_left (guarded hR hq)
      (mul_nonneg coeff_pos.le (bill_nn _)))
  have t:=i.mono' (f:=fun q=>weight a (snap R q))
    ((show Measurable (weight a) by unfold weight;fun_prop).comp (snap_m R)).aestronglyMeasurable b
  exact ⟨t,integral_mono_ae t i (b.mono fun q l=>(le_abs_self _).trans l)⟩

end Lattice
end Volume
end UV.HeatBulk

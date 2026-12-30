import UV.RadialSourceAC

/-! The local square identity, on the manuscript's exact regularity
class. In particular the slope is differentiated only almost everywhere. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace UV.WeightedRadialCurvatureSource
open AbsoluteContinuity WeightedRadialCurvature

def boundary (f g : ℝ → ℝ) (r : ℝ) := g r/r^2 + 2*f r/r^3
def change (f g : ℝ → ℝ) (r : ℝ) := deriv g r/r^2 - 6*f r/r^4
def remainder (f g : ℝ → ℝ) (r : ℝ) := (deriv g r - 12*f r/r^2)^2 / f r

variable {f g : ℝ → ℝ}

theorem boundary_deriv {r : ℝ} (hr : 0<r)
    (hf : HasDerivAt f (g r) r) (hg : HasDerivAt g (deriv g r) r) :
    HasDerivAt (boundary f g) (change f g r) r := by
  unfold boundary
  simp only [div_eq_mul_inv]
  refine ((hg.fun_mul (inv_derivative 2 hr)).fun_add
    ((hf.const_mul 2).fun_mul (inv_derivative 3 hr))).congr_deriv ?_
  unfold change
  push_cast
  field_simp
  ring

theorem split_square {r : ℝ} (hr : 0<r) (hf : 0<f r) :
    remainder f g r = (deriv g r)^2 / f r - 24*change f g r := by
  rw [remainder,change]
  field_simp
  ring

variable (D : SourceFiniteCurvatureProfile f g)
include D

theorem boundary_primitive {a : ℝ} (ha : 0<a) (hb : a≤1) :
    IntervalIntegrable (change f g) volume a 1 ∧
    (∫ r in a..1, change f g r) = boundary f g 1 - boundary f g a := by
  obtain ⟨hf,hg⟩ := segment_ac D ha hb
  have hB : AbsolutelyContinuousOnInterval (boundary f g) a 1 := by
    unfold boundary
    simp only [div_eq_mul_inv]
    exact (hg.fun_mul (reciprocal_ac ha hb 2)).fun_add
      ((hf.const_mul 2).fun_mul (reciprocal_ac ha hb 3))
  have hs : uIcc a 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hb]
    exact Icc_subset_Icc ha.le le_rfl
  have hI : IntervalIntegrable (change f g) volume a 1 := by
    unfold change
    simp only [div_eq_mul_inv]
    exact (((source_acceleration_integrable D).mono_set hs).intervalIntegrable.mul_continuousOn
      (reciprocal_ac ha hb 2).continuousOn).sub
        (((hf.const_mul 6).continuousOn.mul (reciprocal_ac ha hb 4).continuousOn).intervalIntegrable)
  refine ⟨hI,integral_eq_sub_of_ac_hasDeriv_ae hB hI ?_⟩
  filter_upwards [segment_deriv D ha hb] with r h
  exact boundary_deriv h.1 h.2.2.1 h.2.2.2

omit D in
theorem split_integral {a : ℝ} (hb : a ≤ 1) {F R H : ℝ → ℝ} {c : ℝ}
    (hF : IntegrableOn F (Icc a 1)) (hH : IntegrableOn H (Icc a 1))
    (hd : (∫ r in a..1,H r) = c)
    (he : EqOn R (fun r => F r - 24*H r) (Icc a 1)) :
    IntegrableOn R (Icc a 1) ∧
    (∫ r in Icc a 1,F r) = (∫ r in Icc a 1,R r) + 24*c := by
  have h : Integrable (fun r => F r - 24*H r) (volume.restrict (Icc a 1)) :=
    hF.sub (hH.const_mul (24:ℝ))
  refine ⟨IntegrableOn.congr_fun h he.symm measurableSet_Icc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_sub hF (hH.const_mul _),integral_const_mul,
    integral_Icc_eq_integral_Ioc (f:=H),←intervalIntegral.integral_of_le hb,hd,sub_add_cancel]

theorem square_completion {a : ℝ} (ha : 0<a) (hb : a≤1) :
    IntegrableOn (remainder f g) (Icc a 1) ∧
    (∫ r in Icc a 1, (deriv g r)^2/f r) = (∫ r in Icc a 1, remainder f g r) +
      24*(boundary f g 1 - boundary f g a) := by
  obtain ⟨hi,hd⟩ := boundary_primitive D ha hb
  have hc : IntegrableOn (change f g) (Icc a 1) := by
    rw [← uIcc_of_le hb]
    exact (intervalIntegrable_iff' (by finiteness)).mp hi
  have hE := D.action_integrable.mono_set (Icc_subset_Icc ha.le (le_refl (1:ℝ)))
  have he : EqOn (remainder f g)
      (fun r => (deriv g r)^2/f r - 24*change f g r) (Icc a 1) :=
    fun r hr => split_square (ha.trans_le hr.1) (source_profile_positive D ⟨ha.trans_le hr.1,hr.2⟩)
  exact split_integral hb hE hc hd he

end UV.WeightedRadialCurvatureSource

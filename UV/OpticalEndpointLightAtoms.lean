import UV.ContinueRadialPhotonMoments

/-! Squared-frequency probability law from nonnegative oscillator weights. Zero weights do not create atoms, even at a degenerate energy. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

open UV.RadialPhoton
namespace Atoms
variable {I:Type} (s w:I→ℝ) {a b c:ℝ}
variable (p:∀ i,0≤w i) (h:HasSum w 1) (d:∀ i,w i≠0→a≤s i) (l:0≤a)

def law:Measure ℝ:=Measure.sum fun i=>ENNReal.ofReal (w i) • Measure.dirac (s i)

include p h in
theorem probability:IsProbabilityMeasure (law s w):=by
  constructor
  rw [law,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ←ENNReal.ofReal_tsum_of_nonneg p h.summable,h.tsum_eq,ENNReal.ofReal_one]

theorem where_iff (A:Set ℝ) (m:MeasurableSet A):
    law s w A=0 ↔ ∀ i,0<w i→s i∉A:=by
  rw [law,Measure.sum_apply _ m,ENNReal.tsum_eq_zero]
  apply forall_congr'
  intro i
  rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ m,mul_eq_zero,ENNReal.ofReal_eq_zero]
  by_cases q:s i∈A
  · simp [q]
  simp [q]
include d in
theorem above:∀ᵐ z ∂law s w,a≤z:=by
  rw [ae_iff,where_iff _ _ _ (by simp only [not_le]; exact measurableSet_Iio)]
  exact fun i b k=>k (d i b.ne')

include p in
theorem integrate {f:ℝ→ℝ} (v:Integrable f (law s w)):
    (∫ z,f z ∂law s w)=∑' i,w i*f (s i):=by
  rw [law,integral_sum_measure v]
  refine tsum_congr fun i=>?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (p i),smul_eq_mul]

include p h d l
theorem inverse_i (x:ℝ) (o:0<x):Integrable (fun z=> (x+z)⁻¹) (law s w):=by
  letI:=probability s w p h
  refine (integrable_const x⁻¹).mono' ((measurable_const.add measurable_id).inv.aestronglyMeasurable) ?_
  filter_upwards [above s w d] with z hz
  rw [Real.norm_of_nonneg (by have := l.trans hz;positivity)]
  exact inv_anti₀ o (le_add_of_nonneg_right (l.trans hz))

theorem inverse_sum (x:ℝ) (o:0<x):HasSum (fun i=>w i*(x+s i)⁻¹) (photonTransform (law s w) x):=by
  have g:Summable (fun i=>w i*(x+s i)⁻¹):=by
    apply (h.summable.mul_right x⁻¹).of_nonneg_of_le
    · intro i
      by_cases b:w i=0
      · simp [b]
      have u:=l.trans (d i b)
      exact mul_nonneg (p _) (by positivity)
    intro i
    by_cases b:w i=0
    · simp [b]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ o (le_add_of_nonneg_right (l.trans (d i b)))) (p _)
  rw [photonTransform,integrate s w p (inverse_i s w p h d l x o)]
  exact g.hasSum

end Atoms

end UV.RadialLight

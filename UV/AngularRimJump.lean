import UV.ResumeStableCone
import UV.ContinueStableMassiveRemainder

/-! Complex tests through the cone tip with both shell sheets. The finite-height
coefficient is integrated against the actual complex test before splitting. -/
noncomputable section
namespace UV.SectorPlane.AngularRim
open MeasureTheory Real Set Filter
open scoped Topology

abbrev Chart := ℝ × Spatial

theorem against {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g f : α → ℂ)
    (hr : Integrable (fun x => g x * ((f x).re:ℂ)) μ)
    (hi : Integrable (fun x => g x * ((f x).im:ℂ)) μ) :
    Integrable (fun x => g x * f x) μ ∧
    (∫ x,g x * f x ∂μ) = (∫ x,g x * ((f x).re:ℂ) ∂μ) +
      (∫ x,g x * ((f x).im:ℂ) ∂μ) * Complex.I := by
  have h : (fun x => g x * f x) =
      fun x => g x * ((f x).re:ℂ) + g x * ((f x).im:ℂ) * Complex.I := by
    funext x
    rw [mul_assoc,←mul_add,Complex.re_add_im]
  constructor
  · rw [h]; exact hr.add (hi.mul_const _)
  rw [h,integral_add hr (hi.mul_const _),integral_mul_const]

/-- Complex-linear extension of the two real sheet integrals at mass zero. -/
def shell (f : Chart → ℂ) :=
  (fullShellTest 0 (fun q => (f q).re) : ℂ) +
    (fullShellTest 0 (fun q => (f q).im) : ℂ) * Complex.I

def sine (a : ℝ) (q : Chart) := 2*Complex.I * (masslessStableSine a q : ℂ)

theorem sine_real {a : ℝ} (ha : 0 ≤ a) {f : Chart → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun q => sine a q * (f q:ℂ)) := by
  obtain ⟨R,hR,hzero⟩ := exists_cone_test_box hs
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hs
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R ×ˢ Metric.closedBall 0 R)
  · apply ((integrableOn_massless_stable_sine_box hR ha).norm.mul_const
      (‖2*Complex.I‖*C)).mono'
    · exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (masslessStableSine_measurable a))).mul (Complex.continuous_ofReal.measurable.comp
          hf.measurable)).aestronglyMeasurable
    refine .of_forall fun q => ?_
    rw [sine,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left (hC _) (by positivity)).trans_eq (by ring)
  intro q hq
  rw [hzero q hq,Complex.ofReal_zero,mul_zero]

end UV.SectorPlane.AngularRim

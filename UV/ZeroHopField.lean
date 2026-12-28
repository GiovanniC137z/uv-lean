import UV.ZeroOperatorField
import UV.ZeroRelativeOpen
import UV.HeatLinkOpenLaw

/-! Jointly measurable Wilson readouts give strongly measurable
operators and open inverses. Skewness is on the entire cell. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.HeatLinkMaxwell
open scoped ContDiff

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

theorem measurable_hop (D : ChordFrame) {σ : Ω → ℝ} (hσ : Measurable σ)
    (hp : ∀ y, 0 < σ y) (e : ℝ) {A : Ω → OSFourSpace → OSFourSpace}
    (hA : Measurable (Function.uncurry A)) (ha : ∀ y, ContDiff ℝ ∞ (A y))
    (hper : ∀ y, LatticePeriodic D.basis (A y)) :
    StronglyMeasurable (fun y => fullHop D.basis (hp y) e (ha y).continuous) := by
  apply measurable_nuclear (spinBasis D 4)
  · intro i j
    exact one_kernel_measurable (spinVolume D.basis)
      (fun y => fullKernel D.basis (hp y) e (ha y).continuous)
      (spin_kernel_parameter D.basis hσ hp measurable_const hA (fun y => (ha y).continuous)) _ _
  · exact fun y => full_column_sum D (hp y) e (ha y) (hper y)

theorem hop_skew (D : ChordFrame) {σ : ℝ} (hp : 0 < σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (ha : Continuous A)
    (hper : LatticePeriodic D.basis A) : skewReal (fullHop D.basis hp e ha) := by
  intro x
  have h := ContinuousLinearMap.adjoint_inner_left (fullHop D.basis hp e ha) x x
  rw [full_skew hp e ha hper,ContinuousLinearMap.neg_apply,inner_neg_left] at h
  have hr := congrArg Complex.re h
  rw [Complex.neg_re,← inner_conj_symm x (fullHop D.basis hp e ha x), Complex.conj_re] at hr
  linarith

omit [CompleteSpace H] in
theorem skew_difference {A B : H →L[ℂ] H} (a : skewReal A) (b : skewReal B) :
    skewReal (A-B) := by
  intro x
  rw [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,a x,b x,sub_zero]

theorem line_measurable {m : ℝ} (hm : 0 < m) {R : H →L[ℂ] H} (hR : MassIdentity m R)
    (Y : Ω → H →L[ℂ] H) (hs : ∀ y, skewReal (Y y)) (h : StronglyMeasurable Y) :
    StronglyMeasurable (fun y => openLine R (Y y)) := by
  have ht : StronglyMeasurable (fun y => relativeMap R (Y y)) :=
    stronglyMeasurable_const.add (h.mul stronglyMeasurable_const)
  exact stronglyMeasurable_const.mul (measurable_inversion _ ht (fun y => relative_unit hm hR (hs y)))

end UV.RelativeSpectrum
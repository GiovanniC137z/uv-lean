import UV.ZeroPulseTest
import UV.ZeroSpinMoment

/-! A strictly positive relative law cannot erase the transverse
response. The same real pulse tests either carrier spin structure. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.RelativeSoft.FlatPhoton UV.HeatLinkGround
open UV.FurtherCurvatureShell UV.HeatLinkMaxwell UV.NextCurvatureLaw
open UV.ContinueRelativeSpectralMoment
attribute [local instance] Measure.Subtype.measureSpace

local notation "V" => OSFourSpace
variable (D : ChordFrame) {L : ℝ} (hL : 0 < L) (θ : V) (s e : ℝ)

variable {m : ℝ} (hm : 0 < m) (A : AxisSamples D θ)

theorem strict_spin (μ : Measure DepthPoint) [IsProbabilityMeasure μ]
    (k : MeanZeroMode) (p : ℝ) (hk : 0 < k.val 0) (hp : D.mom k = axis p)
    (hs : s ≠ 0) (he : e ≠ 0) :
    ¬ ∀ᵐ y ∂μ.prod (commonGaussian 4), spinShift D hL θ s e y
      (spinFree D hL θ hm (spinTrial D hL (A.k 0))) = 0 := by
  intro h
  obtain ⟨r,hr⟩ := (Measure.ae_ae_of_ae_prod h).exists
  apply pulse_obstruction D hL s e k r p (L*A.w 0) hk hp hs he
  filter_upwards [hr] with X hx
  have hn : UV.ContinueRelativeSpectralMoment.kernel (A.w 0) m ≠ 0 :=
    inv_ne_zero (rest_denominator hm _)
  have hl : (L:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne')
  rw [trial_eigen D hL θ hm _ (A.atRest _),map_smul,smul_eq_zero,or_iff_right hn,
    spinShift,ContinuousLinearMap.smul_apply,smul_eq_zero,or_iff_right hl] at hx
  have hr' := rest_read_eq (D.dilate hL) (L • θ) (rescaled D L s r X) e (A.k 0) hx
  rw [D.dilate_mom,←smul_add,A.atRest,axis,smul_smul] at hr'
  exact hr'

end UV.RelativeSpectrum
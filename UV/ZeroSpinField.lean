import UV.ZeroSpinTail
import UV.ZeroTiltedMaxwell

/-! The dimensionful Wilson perturbation in the cell in units
of L. The shift θ is in physical units. The spin basis at index k
has free momentum D.mom k + θ. -/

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

open scoped ContDiff

abbrev Space := Fiber (D.dilate hL) 4

def spinTrial (k : TorusMode) := vector (spinBasis (D.dilate hL) 4) k restSpin

def spinFree {m : ℝ} (hm : 0 < m) : Space D hL →L[ℂ] Space D hL :=
  free hm (spinBasis (D.dilate hL) 4) (fun k => D.mom k + θ)

def spinShift (y : Draw) : Space D hL →L[ℂ] Space D hL :=
  (L:ℂ)⁻¹ • deltaHop (D.dilate hL) (L • θ) (rescaled D L s y.1 y.2) e

theorem spin_skew (y : Draw) : skewReal (spinShift D hL θ s e y) := by
  have h (t : ℝ) := twisted_skew (D.dilate hL) (L • θ)
    (rescaled D L s y.1 y.2).hs.1 t (rescaled D L s y.1 y.2).ha.continuous
    (rescaled_periodic D L s y.1 y.2 hL)
  intro x
  have hx := skew_difference (h e) (h 0) x
  rw [spinShift,ContinuousLinearMap.smul_apply,inner_smul_left,←Complex.ofReal_inv,
    Complex.conj_ofReal,Complex.ofReal_mul_re]
  exact mul_eq_zero_of_right _ hx

theorem shifted_meas :
    StronglyMeasurable (fun y : Draw => twistedHop (D.dilate hL) (L • θ)
      (rescaled D L s y.1 y.2).hs.1 e (rescaled D L s y.1 y.2).ha.continuous) := by
  let B := fun y : Draw => rescaled D L s y.1 y.2
  have h : Measurable (fun p : Draw × V => phaseField (L • θ) e (B p.1).A p.2) :=
    measurable_const.add (measurable_const.smul (rescaled_meas D L s))
  have hs (y) : ContDiff ℝ ∞ (phaseField (L • θ) e (B y).A) :=
    contDiff_const.add (contDiff_const.smul (B y).ha)
  exact measurable_hop (D.dilate hL)
    (Real.continuous_sqrt.measurable.comp (measurable_subtype_coe.comp measurable_fst))
    (fun y => (B y).hs.1) 1 (A:=fun y => phaseField (L • θ) e (B y).A) h hs
    (fun y => phaseField_periodic _ _ _ (rescaled_periodic D L s y.1 y.2 hL))

theorem spin_meas : StronglyMeasurable (spinShift D hL θ s e) :=
  stronglyMeasurable_const.smul
    ((shifted_meas D hL θ s e).sub (shifted_meas D hL θ s 0))

theorem trial_unit (k : TorusMode) : ‖spinTrial D hL k‖ = 1 :=
  vector_unit _ _

theorem trial_eigen {m w : ℝ} (hm : 0 < m) (k : TorusMode)
    (hk : D.mom k + θ = axis w) :
    spinFree D hL θ hm (spinTrial D hL k) = UV.ContinueRelativeSpectralMoment.kernel w m • spinTrial D hL k :=
  free_rest _ _ _ hm hk

end UV.RelativeSpectrum
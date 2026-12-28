import UV.ZeroBandOrthogonal
import UV.ZeroPulseDerivative

/-! A nonzero response of the actual charged operator is forced by a
single cosine mode in the support of the full Maxwell preparation. -/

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

open scoped RealInnerProductSpace

variable (k : MeanZeroMode) (r : DepthPoint)

theorem axis_transverse (w : ℝ) : ⟪axis w,(osAxis 1).val⟫ = 0 := by
  simp [axis,osAxis,PiLp.inner_apply,EuclideanSpace.single_apply,RCLike.inner_apply]

theorem pulse_obstruction (p q : ℝ) (hk : 0 < k.val 0) (hp : D.mom k = axis p)
    (hs : s ≠ 0) (he : e ≠ 0) :
    ¬ ∀ᵐ X ∂commonGaussian 4, ∀ᵐ x ∂cellVolume (D.dilate hL).basis,
      probePair D r L s e (axis q) X x = probePair D r L s 0 (axis q) X x := by
  intro h
  let F := D.dilate hL
  let c := L * (s * Real.exp (-r.val*‖D.mom k‖))
  have hc : (c:ℂ)/2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hL.ne'
      (mul_ne_zero hs (Real.exp_pos _).ne'))) (by norm_num)
  have hu : ⟪D.mom k,(osAxis 1).val⟫ = 0 := by rw [hp,axis_transverse]
  have hv : ⟪F.mom k,(osAxis 1).val⟫ = 0 := by
    rw [show F.mom k = L • D.mom k from rfl,real_inner_smul_left,hu,mul_zero]
  have ha (x : V) : (rescaled D L s r (pulse D k (osAxis 1) 1)).A x =
      (c * Real.cos ⟪F.mom k,x⟫) • (osAxis 1).val := by
    rw [rescaled_cosine D k _ _ hu hk,mul_one]
    unfold c
    rw [←mul_assoc L,show F.mom k = L • D.mom k from rfl]
  apply band_nonzero F k.val k.property (Real.sqrt r.val) (axis q)
  filter_upwards [pulse_mark_zero D k (osAxis 1) r L s e (axis q) hu hk he h] with x hx
  have hb := band_entry (Real.sqrt_pos.mpr r.property.1) (osAxis 1) (F.mom k) (axis q)
    x ha (axis_transverse q) hv
  rw [entryPair,hb,hb,←mul_add,transverse_row,mul_one] at hx
  exact (mul_eq_zero.mp hx).resolve_left hc

end UV.RelativeSpectrum
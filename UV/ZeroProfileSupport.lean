import UV.ZeroMaxwellSupport
import UV.ChordFlatField

/-! Support in the uniform norm of the four real coordinate
fields on the compact cell, before pullback to its cover. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)


set_option maxHeartbeats 1200000

abbrev Picture := Fin 4 → ContinuousField

def picture (r : ℝ) (X : Sample) : Picture :=
  fun i => component D r (osAxis i) X

def partialPicture (r : ℝ) (S : Finset MeanZeroMode) (X : Sample) : Picture :=
  fun i => ∑ k ∈ S, (exp (-r*‖D.mom k‖) * raw D k (osAxis i) X) • realTorusMode k

theorem picture_cont (r : ℝ) (S : Finset MeanZeroMode) :
    Continuous (partialPicture D r S) := by
  apply continuous_pi
  intro i
  exact continuous_finset_sum _ fun k _ => Continuous.smul
    (continuous_const.mul (by unfold raw compressedGaussianPhoton; fun_prop)) continuous_const

theorem picture_mask (r : ℝ) (S : Finset MeanZeroMode) (X : Sample) :
    partialPicture D r S (mask (blocks S) X) = partialPicture D r S X := by
  funext i
  apply Finset.sum_congr rfl
  intro k hk
  simp [raw,compressedGaussianPhoton,mask,blocks,slot,hk]

variable {r : ℝ} (hr : 0 < r)
include hr

theorem picture_limit (X : Sample) :
    Tendsto (fun S => partialPicture D r S (sample X)) atTop (𝓝 (picture D r X)) :=
  tendsto_pi_nhds.mpr fun i => (term_summable D hr (osAxis i) X).of_norm.hasSum

theorem picture_meas : Measurable (fun X => ‖picture D r X‖) := by
  have hs : Measurable sample := measurable_pi_lambda _ sample_meas
  exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset MeanZeroMode))
    (fun S => (picture_cont D r S).norm.measurable.comp hs)
    (tendsto_pi_nhds.mpr fun X => (picture_limit D hr X).norm)

theorem picture_split (S : Finset MeanZeroMode) (X : Sample) (hx : X ∈ regularSet) :
    picture D r X = partialPicture D r S (mask (blocks S) X) + picture D r (remove S X) := by
  rw [picture_mask,←sub_eq_iff_eq_add]
  funext i
  change component D r (osAxis i) X-component D r (osAxis i) (remove S X) = _
  have he (k) : term D r (osAxis i) (remove S X) k =
      if k ∈ S then 0 else term D r (osAxis i) X k := by
    rw [term,remove_read S hx]
    split <;> simp [term]
  unfold component
  rw [←(term_summable D hr (osAxis i) X).of_norm.tsum_sub
    (term_summable D hr (osAxis i) (remove S X)).of_norm]
  rw [tsum_eq_sum (s:=S) (fun k hk => by rw [he,if_neg hk,sub_self])]
  apply Finset.sum_congr rfl
  intro k hk
  rw [he,if_pos hk,sub_zero,term,read,show sample X = X from if_pos hx]

theorem picture_support (Z : Sample) (z : Picture)
    (hz : Tendsto (fun S => partialPicture D r S Z) atTop (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) : commonGaussian 4 {X | ‖picture D r X - z‖ < ε} ≠ 0 := by
  refine norm_support (picture D r) (partialPicture D r) (picture_cont D r)
    (picture_meas D hr) (picture_split D hr) ?_ Z z ?_ hε
  · intro X hx
    simpa only [picture_mask,show sample X = X from if_pos hx] using picture_limit D hr X
  · simpa only [picture_mask] using hz

end UV.RelativeSoft.FlatPhoton
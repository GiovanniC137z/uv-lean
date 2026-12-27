import UV.ZeroDeletedField

/-! In a fixed physical cell the heat width is L√r. Rescale lengths by
L without changing the photon readout radius. The explicit uniform
bound on six derivatives can only decrease when modes are deleted. -/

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

open UV.RelativeSoft.Chord UV.RelativeSoft.ChordUnits UV.WilsonCharge

open private chordK chordK_nonneg from UV.ChordMaxwellBound
open private chord_field chordComp from UV.ChordFlatBounds

set_option maxHeartbeats 1000000

def chartCost (s : ℝ) := 1 + 16 * |s| * chordK D.gap * D.gap⁻¹

theorem chartCost_one (s : ℝ) : 1 ≤ chartCost D s := by
  have hg := D.gap_pos
  have hK := chordK_nonneg D.gap
  exact le_add_of_nonneg_right (by positivity)

theorem chart_control (s : ℝ) (r : DepthPoint) (X : Sample) (n : ℕ)
    (hn : n ≤ 6) (z : V) :
    ‖iteratedFDeriv ℝ n (chart D s r.val X) z‖ ≤ chartCost D s * size r X := by
  apply (chord_field D s r.property.1 X hn z).trans
  calc
    _ = (16 * |s| * chordK D.gap * D.gap⁻¹) * size r X := by
      unfold chordComp size
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans (size_one r X))

variable (L s : ℝ) (r : DepthPoint) (X : Sample)

def rescaledCost := loss L * (loss ‖pull D‖ * chartCost D s)

theorem rescaledCost_one : 1 ≤ rescaledCost D L s :=
  one_le_mul_of_one_le_of_one_le (loss_one _) (one_le_mul_of_one_le_of_one_le
    (loss_one _) (chartCost_one D s))

def rescaled : Background where
  A := rescale L (field D s r.val X)
  ha := by have := smooth D s r.property.1 X; unfold rescale; fun_prop
  σ := sqrt r.val
  hs := ⟨sqrt_pos.mpr r.property.1,sqrt_le_one.mpr r.property.2⟩
  R := rescaledCost D L s * size r X
  hr := one_le_mul_of_one_le_of_one_le (rescaledCost_one D L s) (size_one r X)
  hb := by
    rw [rescaledCost,mul_assoc,mul_assoc]
    have hu := one_le_mul_of_one_le_of_one_le (chartCost_one D s) (size_one r X)
    exact jet_scale (smooth D s r.property.1 X)
      (one_le_mul_of_one_le_of_one_le (loss_one ‖pull D‖) hu)
      (jet_pull D (chart_smooth D s r.property.1 X) hu (chart_control D s r X)) L

theorem rescaled_periodic (hl : 0 < L) :
    LatticePeriodic (D.dilate hl).basis (rescaled D L s r X).A :=
  ChordUnits.periodic D hl (periodic D s r.val X)

theorem rescaled_meas : Measurable
    (fun p : (DepthPoint × Sample) × V => (rescaled D L s p.1.1 p.1.2).A p.2) :=
  measurable_const.smul ((field_joint_measurable D s).comp
    (measurable_fst.prodMk (measurable_const.smul measurable_snd)))

theorem scaled_equality {κ : ℝ} (hκ : 0 < κ) (m e : ℝ) :
    vacuum D κ m (sampled D s) e (r,X) =
      chordDet (D.dilate (sqrt_pos.mpr hκ)) (rescaled D (sqrt κ) s r X).hs e (sqrt κ*m)
        (rescaled D (sqrt κ) s r X).ha.continuous := by
  unfold vacuum chordDet
  rw [sqrt_mul hκ.le]
  exact congrArg (fun Y => limUnder atTop (fun q : Finset TorusMode => (1+spinCut Y q).det))
    (relative_chord_scaled_matrix D (sqrt_pos.mpr hκ) (rescaled D (sqrt κ) s r X).hs e m
      (smooth D s r.property.1 X).continuous)

end UV.RelativeSoft.FlatPhoton
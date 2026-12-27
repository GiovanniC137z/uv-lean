import UV.ZeroIndependentBlock
import UV.ChordFlatVacuum

/-! A uniform bound on a deleted real block on the physical
reciprocal lattice. Small fractions of its one harmonic factor
also control both undamped boundary tests. -/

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

open private chordK chordK_nonneg chordMode chordMode_sum chord_poly from UV.ChordMaxwellBound

set_option maxHeartbeats 1000000

def attenuation (r : DepthPoint) (waveNum : ℝ) := exp (-(r.val/16)*waveNum)

theorem attenuation_range (r : DepthPoint) {waveNum : ℝ} (hl : 0 ≤ waveNum) :
    0 < attenuation r waveNum ∧ attenuation r waveNum ≤ 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg r.property.1.le (by norm_num))) hl)⟩

def rawCost := chordK D.gap * 16^12 * 2 * D.gap⁻¹ * 4

theorem rawCost_nonneg : 0 ≤ rawCost D := by
  have hp := D.gap_pos
  have := chordK_nonneg D.gap
  unfold rawCost
  positivity

def size (r : DepthPoint) (X : Sample) := (r.val⁻¹)^12 * chordSize X

theorem size_one (r : DepthPoint) (X : Sample) : 1 ≤ size r X :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ ((one_le_inv₀ r.property.1).mpr r.property.2))
    (chordSize_one X)

theorem size_inv (r : DepthPoint) (X : Sample) : r.val⁻¹ ≤ size r X := by
  have := r.property.1
  exact (pow_one r.val⁻¹).symm.le.trans ((pow_le_pow_right₀
    ((one_le_inv₀ r.property.1).mpr r.property.2) (by decide : 1 ≤ 12)).trans
      (le_mul_of_one_le_right (by positivity) (chordSize_one X)))

theorem raw_discount (r : DepthPoint) (u : UnitVector V) (X : Sample) (k : MeanZeroMode) :
    √2 * |read D (r.val/16) u X k| ≤ rawCost D * size r X := by
  have hr := r.property.1
  have hp : 0 < r.val/16 := by positivity
  have h := compare D hp u X k 0 (chord_poly D.gap_pos hp (by decide : 0 ≤ 6) k)
  rw [pow_zero,one_mul] at h
  apply h.trans
  have hn (l) : 0 ≤ chordMode X l :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (rawRegularization_nonneg _) (abs_nonneg _)
  have hK := chordK_nonneg D.gap
  have hg := D.gap_pos
  apply (mul_le_mul_of_nonneg_left (((chordMode_sum X).1.le_tsum k (fun j _ => hn j)).trans
    (chordMode_sum X).2) (by positivity : 0 ≤ chordK D.gap * ((r.val/16)⁻¹)^12 * 2 * D.gap⁻¹)).trans_eq
  unfold rawCost size
  rw [inv_div,div_eq_mul_inv]
  ring

theorem boundary_discount (r : DepthPoint) (u : UnitVector V) {X : Sample}
    (hx : X ∈ regularSet) (k : MeanZeroMode) :
    attenuation r ‖D.mom k‖ * |raw D k u X| ≤ rawCost D * size r X := by
  have h := raw_discount D r u X k
  rw [read,sample,if_pos hx,abs_mul,abs_of_pos (exp_pos _)] at h
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ exp (-(r.val/16)*‖D.mom k‖) *
    |raw D k u X|) (Real.one_le_sqrt.mpr (by norm_num))).trans h

theorem term_discount (r : DepthPoint) (u : UnitVector V) (X : Sample) (k : MeanZeroMode) :
    ‖term D r.val u X k‖ ≤ rawCost D * size r X * (attenuation r ‖D.mom k‖)^12 := by
  have hw := attenuation_range r (norm_nonneg (D.mom k))
  have he : read D r.val u X k =
      attenuation r ‖D.mom k‖ ^ 15 * read D (r.val/16) u X k := by
    unfold read attenuation
    rw [←mul_assoc,←Real.exp_nat_mul,←Real.exp_add]
    congr 2
    push_cast
    ring
  rw [term,norm_smul,Real.norm_eq_abs,he,abs_mul,abs_of_nonneg (pow_nonneg hw.1.le _)]
  rw [mul_assoc,mul_comm (|read ..|),mul_comm]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (realTorusMode_norm_bound k)
    (abs_nonneg _)).trans (raw_discount D r u X k))
    (pow_le_pow_of_le_one hw.1.le hw.2 (by decide : 12 ≤ 15)) (pow_nonneg hw.1.le _)
    (mul_nonneg (rawCost_nonneg D) (zero_le_one.trans (size_one r X)))

end UV.RelativeSoft.FlatPhoton
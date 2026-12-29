import UV.HeatLinkScoreConverge
import UV.HeatLinkScoreMoments

/-! The projected determinant is differentiated in the actual Fourier test. All regularity and curvature inputs to the finite Gaussian comparison are derived here. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.HeatBulk.Variation
variable {a m R : ℝ}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  (s : Finset MeanZeroMode) (u : Harmonics.Slots s → ℝ)

def face (hr : 0 < R) (a : ℝ) (s : Finset MeanZeroMode) (u : Harmonics.Slots s → ℝ) :=
  finiteField hr a (fun i : s => i.val) u

def W (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (s : Finset MeanZeroMode)
    (u : Harmonics.Slots s → ℝ) (x : Sample) :=
  weight (truncated hr a s x) (face hr a s u) e ha m

def S (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (s : Finset MeanZeroMode)
    (u : Harmonics.Slots s → ℝ) (x : Sample) :=
  speed (truncated hr a s x) (face hr a s u) e ha m

def H (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (s : Finset MeanZeroMode)
    (u : Harmonics.Slots s → ℝ) (x : Sample) :=
  second (truncated hr a s x) (face hr a s u) e ha m

def reading (s : Finset MeanZeroMode) (u : Harmonics.Slots s → ℝ) (x : Sample) :=
  pairing u (cut s x)

include hR
theorem evaluate (x : Sample) (t : ℝ) :
    W hr ha m e s u x t = exp (logProjected hr ha e m (fun i : s => i.val) (cut s x+t • u)) := by
  rw [Variation.link hr hR ha e]
  exact (Real.exp_log (weight_pos ha e m _)).symm

theorem at_panel (x : Sample) :
    (Volume.tilt hr hR ha e m s).f x = W hr ha m e s u x 0 := by
  rw [evaluate hr hR,zero_smul,add_zero]
  exact exponential hr ha e s m x

theorem valid : Regular (commonGaussian 4) (W hr ha m e s u) := by
  refine ⟨fun t => ?_,fun x => smooth_weight _ _ _ _,fun n => ?_⟩
  · simp_rw [evaluate hr hR]
    exact ((projected_cont hr hR ha e _ m).rexp.measurable.comp
      ((cut_law s).measurable.add measurable_const)).aestronglyMeasurable
  exact ⟨cap (frame hr) ha m e (face hr a s u).M n,fun x => jet_bound _ _ _ _ _⟩

theorem actual_balance :
    Balance (commonGaussian 4) (W hr ha m e s u) (reading s u) (power u) (weak a hm e) :=
  marginal u (cut_law s) (projected_cont hr hR ha e _ m) (Volume.ceiling hr ha e s)
    (evaluate hr hR ha e s u) (valid hr hR ha e s u)
    ((pair_mem s u).integrable (by norm_num)) (weak_nn hm e)
    (projected_second hr hR ha hm e _ Subtype.val_injective)


end UV.HeatBulk.Score

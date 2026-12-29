import UV.HeatLinkScoreLinear

/-! Linearity of the actual projected score at every real background. The single logarithm is that of the shifted charged kernel. -/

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
  (s : Finset MeanZeroMode)
  (x : Sample)

include hR
theorem panel_derivative (u : Harmonics.Slots s → ℝ) :
    HasDerivAt (fun t : ℝ =>
      logProjected hr ha e m (fun i : s => i.val) (cut s x+t • u))
      (S hr ha m e s u x) 0 := by
  simp_rw [Variation.link hr hR]
  exact ((Variation.smooth (m:=m) (truncated hr a s x) (face hr a s u) e ha).differentiable
    (by norm_num) 0).hasDerivAt

include hm in
theorem panel_add (u v : Harmonics.Slots s → ℝ) :
    S hr ha m e s (u+v) x = S hr ha m e s u x + S hr ha m e s v x := by
  let F := fun z => logProjected hr ha e m (fun i : s => i.val) (cut s x+z)
  have j : ∀ u, HasDerivAt (fun t : ℝ => F (t • u)) (S hr ha m e s u x) 0 :=
    panel_derivative hr hR ha e s x
  refine additive j ?_ u v
  intro w
  refine ⟨weak a hm e * power w,fun z t => ?_⟩
  have h := (abs_le.mp (projected_second hr hR ha hm e (fun i : s => i.val)
    Subtype.val_injective (cut s x+z) (t • w))).2
  rw [power_smul,add_assoc (cut s x) z,add_sub_assoc (cut s x) z] at h
  refine h.trans_eq ?_
  unfold weak
  ring

theorem panel_smul (c : ℝ) (u : Harmonics.Slots s → ℝ) :
    S hr ha m e s (c • u) x = c * S hr ha m e s u x := by
  let F := fun z => logProjected hr ha e m (fun i : s => i.val) (cut s x+z)
  have j : ∀ u, HasDerivAt (fun t : ℝ => F (t • u)) (S hr ha m e s u x) 0 :=
    panel_derivative hr hR ha e s x
  exact homogeneous j c u


end UV.HeatBulk.Score

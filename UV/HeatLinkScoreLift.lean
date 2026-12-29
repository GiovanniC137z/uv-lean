import UV.HeatLinkScoreProjectedLinear

/-! Pass simultaneous linearity to the actual score in the normalized L² space by Fourier exhaustion for each fixed pair of directions. -/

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
open ContinuousLinearMap

variable (u v : Input)
theorem clip_add (s : Finset MeanZeroMode) :
    cut s (raw (u+v : Input)) = cut s (raw u) + cut s (raw v) := by
  funext i
  simp only [slot_read,Pi.add_apply,lp.coeFn_add]

theorem clip_smul (c : ℝ) (s : Finset MeanZeroMode) :
    cut s (raw (c • u : Input)) = c • cut s (raw u) := by
  funext i
  simp only [slot_read,Pi.smul_apply,lp.coeFn_smul]

include hR
theorem at_input :
    ∀ᵐ x ∂(Volume.density hr hR ha m e).lawMeasure,
      Tendsto (fun s => S hr ha m e s (cut s (raw u)) x) atTop
        (𝓝 (score hr ha m e u x)) :=
  (Volume.density hr hR ha m e).ac.ae_le
    (score_limit hr hR ha e u (UV.PhotonLimit.slot_sum u).summable)

include hm in
theorem add_ae :
    ∀ᵐ x ∂(Volume.density hr hR ha m e).lawMeasure,
    score hr ha m e (u+v : Input) x = score hr ha m e u x + score hr ha m e v x := by
  filter_upwards [at_input (m:=m) hr hR ha e (u+v),at_input (m:=m) hr hR ha e u,
    at_input (m:=m) hr hR ha e v] with x r p q
  refine tendsto_nhds_unique r ((p.add q).congr fun s => ?_)
  rw [clip_add,panel_add hr hR ha hm]

theorem smul_ae (c : ℝ) :
    ∀ᵐ x ∂(Volume.density hr hR ha m e).lawMeasure,
    score hr ha m e (c • u : Input) x = c * score hr ha m e u x := by
  filter_upwards [at_input (m:=m) hr hR ha e (c • u),at_input (m:=m) hr hR ha e u]
    with x r p
  refine tendsto_nhds_unique r ((p.const_mul c).congr fun s => ?_)
  rw [clip_smul,panel_smul hr hR]


end UV.HeatBulk.Score

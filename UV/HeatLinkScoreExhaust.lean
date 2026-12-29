import UV.HeatLinkScoreProjected

/-! The whole-mode panels exhaust the free Hilbert space, with the correct variance and no missing real Fourier coordinates. -/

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
  (u : Sample) (hu : Summable fun i => u i ^ 2)

def panel (s : Finset MeanZeroMode) : Finset (ModeSlot 4) := Finset.univ.image (embed s)

theorem exhaustive : Tendsto panel atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  intro i hi
  have q : i.1 ∈ s := hs (Finset.mem_image_of_mem Prod.fst hi)
  exact Finset.mem_image.mpr ⟨(⟨i.1,q⟩,i.2),Finset.mem_univ _,rfl⟩

def partialReading (u : Sample) (s : Finset MeanZeroMode) :=
  ∑ i ∈ panel s, summand normalized_law u i

theorem identify (s : Finset MeanZeroMode) :
    ⇑(partialReading u s) =ᵐ[commonGaussian 4] reading s (cut s (raw u)) := by
  filter_upwards [partial_ae normalized_law u (panel s)] with x hx
  unfold partialReading
  rw [hx,SlabPhoton.cylinder,panel,Finset.sum_image (embed_inj s).injOn]
  simp only [reading,pairing,slot_read]
  rfl

include hu
theorem reading_limit :
    Tendsto (partialReading u) atTop (𝓝 (isonormal normalized_law u)) :=
  (summand_summable normalized_law u hu).hasSum.comp exhaustive

theorem power_limit :
    Tendsto (fun s => power (cut s (raw u))) atTop (𝓝 (free u)) := by
  refine (hu.hasSum.comp exhaustive).congr fun s => ?_
  simp only [Function.comp_apply,panel,Finset.sum_image (embed_inj s).injOn,power,slot_read]


end UV.HeatBulk.Score

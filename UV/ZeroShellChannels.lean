import UV.InvariantMassChannels
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Use Lebesgue measure on each full rest channel. In particular the Hilbert space retains all channels even if some prepared coefficients vanish. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass

def total : Measure Channels :=
  Measure.sum fun n => (volume : Measure (Relative n)).map (Sigma.mk n)

theorem borel_image (n : ℕ) {s : Set (Relative n)} (hs : MeasurableSet s) :
    @MeasurableSet Channels (borel Channels) (Sigma.mk n '' s) := by
  letI : MeasurableSpace Channels := borel Channels
  letI : BorelSpace Channels := ⟨rfl⟩
  have he : MeasurableEmbedding (Sigma.mk n : Relative n → Channels) :=
    (Topology.IsOpenEmbedding.sigmaMk (σ:=Relative) (i:=n)).measurableEmbedding
  exact he.measurableSet_image' hs

instance channelBorel : BorelSpace Channels := by
  have ho : OpensMeasurableSpace Channels := by
    apply opensMeasurableSpace_iff_forall_measurableSet.mpr
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact ((isOpen_sigma_iff.mp hs) n).measurableSet
  refine ⟨le_antisymm ?_ ho.borel_le⟩
  intro s hs
  have he : s = ⋃ n,Sigma.mk n '' (Sigma.mk n ⁻¹' s) := by
    ext ⟨n,k⟩
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨n,k,h,rfl⟩
    · intro h
      obtain ⟨j,x,hx,eq⟩ := mem_iUnion.mp h
      rw [←eq]
      exact hx
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply borel_image
  exact MeasurableSpace.measurableSet_iInf.mp hs n

theorem total_channel (n : ℕ) {s : Set (Relative n)} (hs : MeasurableSet s) :
    total (Sigma.mk n '' s) = volume s := by
  have he : MeasurableEmbedding (Sigma.mk n : Relative n → Channels) :=
    (Topology.IsOpenEmbedding.sigmaMk (σ:=Relative) (i:=n)).measurableEmbedding
  have hm := he.measurableSet_image' hs
  rw [total,Measure.sum_apply _ hm,tsum_eq_single n]
  · rw [Measure.map_apply he.measurable hm,preimage_image_eq _ he.injective]
  · intro j hj
    have hz : (Sigma.mk j : Relative j → Channels) ⁻¹' (Sigma.mk n '' s) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro k ⟨x,_,hx⟩
      exact hj (congrArg Sigma.fst hx.symm)
    rw [Measure.map_apply (continuous_sigmaMk (σ:=Relative) (i:=j)).measurable hm,hz,measure_empty]

instance local_channels : IsLocallyFiniteMeasure total := by
  constructor
  rintro ⟨n,k⟩
  refine ⟨Sigma.mk n '' Metric.ball k 1,
    (isOpenMap_sigmaMk (σ:=Relative) (i:=n) (Metric.ball k 1) Metric.isOpen_ball).mem_nhds
      (mem_image_of_mem _ (Metric.mem_ball_self one_pos)),?_⟩
  rw [total_channel n Metric.isOpen_ball.measurableSet]
  exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    ((isCompact_closedBall k 1).measure_lt_top)

end UV.MassShell
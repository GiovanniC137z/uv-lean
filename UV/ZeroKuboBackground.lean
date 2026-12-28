import UV.ZeroKuboTorus
import UV.ZeroHeatRestore

/-! Smooth periodic backgrounds use the same slab determinant and massive hopping as the source. The finite-volume weight is uniformly bounded for all real backgrounds. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft UV.HeatLinkDeterminant UV.CellSpectrum UV.BoundedHop
open scoped ContDiff
structure Connection (b : Frame) extends UV.BoundedHop.Field where
  smooth : ContDiff ℝ ∞ A
  periodic : LatticePeriodic b A

variable {b : Frame} {a : ℝ} (ha : 0<a) (e m : ℝ)
def position (b : Frame) := ChordFrame.ofBasis b
def weightAt (F : Connection b) := scalarDet (position b) ha F.toField m e
def logAt (F : Connection b) := Real.log (weightAt ha e m F)
def maxWeight (b : Frame) := Real.exp ((‖(m:ℂ)⁻¹‖ * (endpoint_entry_bound b ha).choose *
  (chiralVolume b).real univ)^2)

theorem weight_interval (F : Connection b) :
    1 ≤ weightAt ha e m F ∧ weightAt ha e m F ≤ maxWeight ha m b := by
  let K := chiralKernel false b ha e m F.ha
  let d := spinBasis (position b) 2
  let v := fun i => SlabKernel.operator (chiralVolume b) K (d i)
  have hs := SlabKernel.operator_square_columns (chiralVolume b) K d
  obtain ⟨_,hl,hu⟩ := chiral_vacuum_bounds v hs
  refine ⟨hl,hu.trans (Real.exp_le_exp.mpr ?_)⟩
  have h := table_bound (chiralVolume b) d K
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [table_sq] at h'
  exact h'

theorem weight_pos (F : Connection b) : 0<weightAt ha e m F :=
  lt_of_lt_of_le zero_lt_one (weight_interval ha e m F).1

theorem exact_weight (F : Connection b) :
    (weightAt ha e m F:ℂ) = UV.WilsonCharge.restoredHS
      (jetTable b ha F.toField (blockBasis (position b)) m 0 e) :=
  scalarDet_eq (position b) ha F.toField m F.smooth F.periodic e

end UV.SlabPhoton.Periodic

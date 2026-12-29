import UV.HeatBulkGramCoordinates
import UV.PhotonLimitAllChannels
import UV.PhotonLimitFormLimit

/-! Simultaneous compactness for the sixteen entries with positive tail averages. All polarizations use the same weights and exceptional set. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
namespace Model.Run
variable {M:Model} {t:ℕ→Box} (G:M.Run t)
open scoped BoundedContinuousFunction
open BoundedContinuousFunction
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
open ConvexLimit

structure Density (G:M.Run t) where
  r:ℕ→ℕ
  late:Tendsto r atTop atTop
  mix:∀ n,Blend (r n)
  D:V→Table
  measurable:∀ j,Measurable (fun p=>D p j)
  joint:∀ᵐ p:V ∂volume,∀ j,Tendsto (fun n=>(mix n).avg (fun i=>M.table (t i) p j))
    atTop (𝓝 (D p j))

theorem density_exists:Nonempty G.Density:=by
  obtain ⟨r,l,b,g,h,z⟩:=arrays (μ:=volume) (fun i j p=>M.table (t i) p j)
    (fun _ _=>Lattice.lift_m ..) (fun _ _ _=>M.table_abs ..) Lattice.guard
    (by unfold Lattice.guard Lattice.shell;fun_prop) Lattice.guard_int Lattice.guard_pos
  exact ⟨⟨r,l,b,fun p j=>g j p,h,z⟩⟩

namespace Density
variable {G} (W:G.Density)
def Good (p:V):Prop:=p≠0 ∧ ∀ j,Tendsto (fun n=>(W.mix n).avg (fun i=>M.table (t i) p j))
    atTop (𝓝 (W.D p j))
theorem good:∀ᵐ p:V ∂volume,W.Good p:=Lattice.no_zero.and W.joint

theorem approach {p:V} (h:W.Good p) (v w:V):
    Tendsto (fun n=>(W.mix n).avg (fun i=>contract (M.table (t i) p) v w)) atTop
      (𝓝 (contract (W.D p) v w)):=by
  simp only [contract,Blend.sum,Blend.lin]
  exact tendsto_finset_sum _ fun i _=>tendsto_finset_sum _ fun j _=>
    (h.2 (i,j)).const_mul _
end Density

end Model.Run
end Volume
end UV.HeatBulk

import UV.HeatBulkSpectrumLaw

/-! The matrix bounds imply exact annihilation of longitudinal inputs in both slots. The transverse inequality has the full unsmoothed Maxwell denominator. -/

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
namespace Model
variable (M:Model) (B:Box)
open Fourier
variable (k:MeanZeroMode) (v w:V)
set_option synthInstance.maxHeartbeats 150000

namespace Bounds
variable {M} {p:V} {T:V→V→ℝ} (b:M.Bounds p T)
include b

theorem nonneg (v:V):0≤T v v:=by
  refine le_trans ?_ (b.bracket v).1
  have a:=(M.modulation_range p).1
  unfold low
  positivity

theorem kills (v:V) (l:Bilinear T):T p v=0 ∧ T v p=0:=by
  have e:T p p=0:=by
    refine le_antisymm ((b.bracket p).2.trans ?_) (b.nonneg _)
    rw [high,plane,Submodule.starProjection_orthogonalComplement_singleton_eq_zero]
    simp
  have a (s:ℝ):0≤2*s*T p v+T v v:=by
    have q:=b.nonneg (s • p+v)
    rw [(l ..).1,(l s p v p).2,(l s p v v).2,b.symmetry v p,e] at q
    linarith
  have z:T p v=0:=by
    by_contra r
    have w:=a ((-1-T v v)/(2*T p v))
    have q:2*((-1-T v v)/(2*T p v))*T p v= -1-T v v:=by field_simp
    linarith
  rw [b.symmetry v p,z]
  exact ⟨rfl,rfl⟩

theorem shortage (r:‖p‖<M.r) (v:V) (h:⟪p,v⟫=0):
    T v v≤(1-M.c*M.e^2)*‖v‖^2/‖p‖^2:=by
  refine (b.soft r v).trans_eq ?_
  rw [plane_fix h,div_eq_mul_inv,mul_comm]
end Bounds

end Model
end Volume
end UV.HeatBulk

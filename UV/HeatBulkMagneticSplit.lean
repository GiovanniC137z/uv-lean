import UV.HeatBulkSoftLimit

/-! The zeroth coordinate is the Euclidean carrier frequency. The other three are spatial wave numbers. This splitting preserves the underlying volume exactly. -/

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
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000

abbrev S:=EuclideanSpace ℝ (Fin 3)
abbrev Event:=ℝ×S
def split:V ≃ᵐ Event:=
  (EuclideanSpace.measurableEquiv (Fin 4)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin 3)).symm))

theorem split_volume:MeasurePreserving split volume (volume.prod volume):=by
  have h:=((MeasurePreserving.id (volume:Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 4=>ℝ) 0).comp
        (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)))
  simpa only [Measure.volume_eq_prod] using h

def resolve:V≃L[ℝ]Event:=
  (show V≃ₗ[ℝ] Event from {split.toEquiv with
    map_add':=by intro x y;rfl
    map_smul':=by intro a x;rfl}).toContinuousLinearEquiv

def join (q:ℝ) (k:S):V:=split.symm (q,k)
variable (q:ℝ) (k:S) (p:V)
theorem join_split:join (split p).1 (split p).2=p:=split.symm_apply_apply p
theorem split_join:split (join q k)=(q,k):=split.apply_symm_apply _
theorem carrier:join q k 0=q:=congrArg Prod.fst (split_join q k)
theorem spatial (i:Fin 3):join q k i.succ=k i:=
  congrArg (fun u:Event=>u.2 i) (split_join q k)
theorem reverse:join (-q) (-k)= -join q k:=map_neg resolve.symm (q,k)
theorem length:‖join q k‖^2=q^2+‖k‖^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,carrier,Real.norm_eq_abs,sq_abs,
    EuclideanSpace.norm_sq_eq]
  simp only [spatial]

end Magnetic
end Volume
end UV.HeatBulk

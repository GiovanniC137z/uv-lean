import UV.HeatBulkTransfer
import UV.HeatBulkBox

/-! The per-volume screened Maxwell sum is bounded independently of the torus size and the finite projection. Both the real and imaginary phase labels are counted once. -/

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
open UV.OpticalMoment.Model.Tower
namespace Lattice

variable {R a:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a)
theorem tag_cost (k:MeanZeroMode):
    amp hr a k^2=(1/R)^4*weight a (momentum R k):=by
  have v:=vol_pos hr
  rw [amp,div_pow,mul_pow,Harmonics.normalize,div_pow,Real.sq_sqrt v.le,
    vol_eq,weight,coeff,momentum_norm hr,screen,show -(a/R)*latticeFrequency k= -a*(latticeFrequency k/R) by ring]
  rw [inv_div]
  simp only [div_pow,mul_pow]
  ring

include hR ha in
theorem mass (s:Finset MeanZeroMode):
    capCost hr a (fun k:s=>k.val)≤uniform a:=by
  have l:lift R (fun k=>weight a (momentum R k))=(fun q=>weight a (snap R q)):=by
    funext q
    unfold lift blank
    split
    next h=>exact congrArg (weight a) (mark_mode R ⟨key R q,h⟩).symm
    next h=>
      have e:snap R q=0:=(congrArg (mark R) (not_not.mp h)).trans (mark_zero R)
      simp [e,weight]
  obtain ⟨i,b⟩:=estimate hR ha
  rw [←l] at i b
  have z:=accounted hr _ i
  simp_rw [←tag_cost hr] at z
  unfold capCost
  exact (Finset.sum_attach s (fun k=>amp hr a k^2)).le.trans
    ((sum_le_hasSum s (fun _ _=>sq_nonneg _) z).trans b)

end Lattice
end Volume
end UV.HeatBulk

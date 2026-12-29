import UV.HeatBulkStrength

/-! Recover the actual four-volume from the period frame, fixing all factors of 2π in the density of modes. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)


theorem axis_value (x:V) (j:Fin 4):
    (frame hr).repr x j*(2*π*R)=x j:=by
  have a:=congrArg (EuclideanSpace.proj j : V →L[ℝ] ℝ) ((frame hr).sum_repr x)
  rw [map_sum] at a
  change (∑ i:Fin 4,(frame hr).repr x i*frame hr i j)=x j at a
  simpa [frame_axis] using a

theorem box_eq:
    ZSpan.fundamentalDomain (frame hr)=WithLp.ofLp ⁻¹' (univ.pi fun _:Fin 4=>Ico (0:ℝ) (2*π*R)):=by
  ext x
  rw [ZSpan.mem_fundamentalDomain]
  change _ ↔ ∀ i∈(univ:Set (Fin 4)), x i∈Ico (0:ℝ) (2*π*R)
  simp only [mem_univ,true_implies,mem_Ico]
  apply forall_congr'
  intro i
  have h:0<2*π*R:=by positivity
  have t:(frame hr).repr x i=x i/(2*π*R):=(eq_div_iff h.ne').mpr (axis_value hr x i)
  rw [t,le_div_iff₀ h,div_lt_iff₀ h,zero_mul,one_mul]

theorem vol_eq:vol hr=(2*π*R)^4:=by
  let b:=fun _:Fin 4=>2*π*R
  have t:MeasurableSet (univ.pi fun i=>Ico (0:ℝ) (b i)):=
    MeasurableSet.univ_pi fun _=>measurableSet_Ico
  rw [vol,cellVolume,Measure.real,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,box_eq,(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage t.nullMeasurableSet,
    Real.volume_pi_Ico_toReal (a:=fun _=>0) (b:=b) (fun i=>by unfold b;positivity)]
  simp [b]

end Volume
end UV.HeatBulk

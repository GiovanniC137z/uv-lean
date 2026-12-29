import UV.HeatBulkDetectorSize

/-! Uniform square budget and fixed-volume absolute summability for the test packet. The reciprocal zero mode contributes nothing. -/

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
open Lattice Action PhotonLimit
open scoped Classical
namespace Detector
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
variable (k:MeanZeroMode) (x y v w:V)

def ceiling (q:V):=budget*(390625*Lattice.guard q)
def total:=∫ q,ceiling q
theorem ceil_nn (q:V):0≤ceiling q:=mul_nonneg budget_pos.le
  (mul_nonneg (by norm_num) (guard_pos _).le)
theorem total_nn:0≤total:=integral_nonneg ceil_nn
theorem ceil_int:Integrable ceiling:=(guard_int.const_mul _).const_mul _

include hR
theorem lifted:∀ᵐ p:V ∂volume,
    lift R (fun i=>budget*Lattice.guard (momentum R i)) p≤ceiling p:=by
  filter_upwards [no_zero] with p hp
  unfold lift blank
  split
  next h=>
    dsimp only
    rw [←mark_mode]
    exact mul_le_mul_of_nonneg_left (guarded hR hp) budget_pos.le
  exact ceil_nn p

theorem walls : ∀ s:Finset MeanZeroMode,∑ i∈s,wall hr i^2≤total:=by
  let g:=fun i=>budget*Lattice.guard (momentum R i)
  have b (p:V):0≤lift R g p:=by
    unfold lift blank
    split
    · exact mul_nonneg budget_pos.le (guard_pos _).le
    exact le_rfl
  have i:Integrable (lift R g):=ceil_int.mono' (lift_m ..).aestronglyMeasurable
    ((lifted hR).mono fun p h=>by rw [Real.norm_of_nonneg (b p)];exact h)
  intro s
  apply (Finset.sum_le_sum (fun j _=>wall_sq hr j)).trans
  apply (sum_le_hasSum s _ (accounted hr g i)).trans
  · exact integral_mono_ae i ceil_int (lifted hR)
  · intro j _
    exact (sq_nonneg _).trans (wall_sq hr j)

theorem sum_wall:Summable (wall hr):=by
  have h:Summable (fun k:MeanZeroMode=>shell (momentum R k)):=by
    have s:=(Soft.packet_sum hr hR).comp_injective
      (Subtype.val_injective (p:=fun k:TorusMode=>k≠0))
    simpa only [Function.comp_def,Soft.grid,mark_mode,normalPacketWeight,shell,one_div] using s
  apply (h.mul_left (mass hr*√2*8*(1+R))).of_nonneg_of_le (fun i=>(wall_pos hr i).le)
  intro i
  have u:‖momentum R i‖⁻¹≤R:=by
    rw [inv_le_comm₀ (norm_pos_iff.mpr (mom_ne hr i)) hr,←one_div]
    exact momentum_gap hr i
  rw [wall_id]
  have:=mass_pos hr
  have:=smooth_pos (momentum R i)
  calc
    _≤mass hr*√2*(8*shell (momentum R i))*(1+R):=by
      have h:0≤shell (momentum R i):=by unfold shell;positivity
      gcongr
      exact smooth_le _
    _= _:=by ring

end Detector
end Volume
end UV.HeatBulk

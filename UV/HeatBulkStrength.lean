import UV.HeatBulkRay

/-! Uniform squared dual norm of a line functional. The finite slot budget uses the decaying transverse transfer on every mode. -/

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

open PhotonLimit UV.RelativeSoft.Chord Fluctuation
variable {I:Type} [Fintype I] (k:I→MeanZeroMode)

open private frequency_ge_one from UV.HeatLinkMaxwellModes
def amp (hr:0<R) (a:ℝ) (j:MeanZeroMode):=Harmonics.normalize hr*screen a R j/latticeFrequency j
theorem amp_nn (a:ℝ) (j:MeanZeroMode):0≤amp hr a j:=by
  have:=vol_pos hr
  have:=zero_lt_one.trans_le (frequency_ge_one j)
  unfold amp Harmonics.normalize screen
  positivity

def capCost (hr:0<R) (a:ℝ) (k:I→MeanZeroMode):=∑ i,amp hr a (k i)^2

theorem physical_bound (Y:Slots I→ℝ) (x:V):
    ‖(finiteField hr a k Y).A x‖≤√2*(∑ i,amp hr a (k i)*‖input Y i‖):=by
  change ‖∑ i,shape R (k i) x • loadMode hr a (k i) (input Y i)‖≤_
  rw [Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _=>?_)
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul ((shape_bound ..).trans (realTorusMode_norm_bound _)) _ (norm_nonneg _) (sqrt_nonneg _)
  change ‖amp hr a (k i) • transverse (k i) (input Y i)‖≤_
  rw [norm_smul,Real.norm_of_nonneg (amp_nn ..)]
  exact mul_le_mul_of_nonneg_left (norm_transverse _ _) (amp_nn ..)

theorem strength (p z:V):
    power (reads hr k a p z)≤2*capCost hr a k*‖z‖^2:=by
  let Y:=reads hr k a p z
  have b:=UV.BoundedHop.line_size (physical_bound (a:=a) hr k Y) p z
  rw [readout] at b
  have w:0≤power Y:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have g:power Y≤√2*(∑ i,amp hr a (k i)*‖input Y i‖)*‖z‖:=by
    simpa only [power,pairing,sq,Y] using (le_abs_self _).trans b
  have l:0≤capCost hr a k:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  rcases w.eq_or_lt with h|h
  · exact h.ge.trans (by positivity)
  apply le_of_mul_le_mul_right _ h
  rw [←sq]
  refine (pow_le_pow_left₀ w g 2).trans ?_
  apply le_trans (b:=2*(capCost hr a k*power Y)*‖z‖^2)
  · rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num: (0:ℝ)≤2)]
    have i:=(Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i=>amp hr a (k i))
      (fun i=>‖input Y i‖)).trans (mul_le_mul_of_nonneg_left (input_price Y) l)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i (by norm_num:(0:ℝ)≤2)) (sq_nonneg _)
  · exact le_of_eq (by ring)

end Volume
end UV.HeatBulk

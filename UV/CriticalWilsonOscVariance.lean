import UV.CriticalWilsonOscillation

/-! Variance of the sampled chord gradient, including the whole frequency axis along the chord. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton

def grow (σ:ℝ) (z:V):=1+(‖z‖/σ)^2
def gauge (r σ:ℝ) (z:V):=√(σ/r^3)*grow σ z

theorem grow_one (σ:ℝ) (z:V):1≤grow σ z:=le_add_of_nonneg_right (sq_nonneg _)
theorem grow_pos (σ:ℝ) (z:V):0<grow σ z:=zero_lt_one.trans_le (grow_one σ z)
include hr in
theorem gauge_pos {σ:ℝ} (hs:0<σ) (z:V):0<gauge r σ z:=
  mul_pos (by positivity) (grow_pos _ _)

variable (s:ℝ) (x z:V) (u:UnitVector V)

include hr in
theorem oscillator (k:MeanZeroMode):
    heatVariance D r k * (s*chordMode D k x z u)^2 ≤ 18*s^2*band D r z k:=by
  have p:=gap_pos D k
  have h:exp (-r*‖D.mom k‖)^2≤exp (-r*‖D.mom k‖):=by
    rw [sq]
    exact mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith))
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (chordMode_le D k x z u) 2)
    (sq_nonneg s)) (show 0≤heatVariance D r k from sq_nonneg _)).trans
  unfold heatVariance band
  rw [div_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (by norm_num:(0:ℝ)≤2)]
  convert mul_le_mul_of_nonneg_right h
    (by positivity:0≤18*s^2*((1+|⟪D.mom k,z⟫|)⁻¹)^2) using 1
  · field_simp
    ring
  · ring

def chordCost (s:ℝ) := 18*s^2*angleCost D

include hr r1 in
theorem osc_variance {σ:ℝ} (hs:0<σ) (hσ:σ≤1) (F:Finset MeanZeroMode):
    (∑ k∈F, heatVariance D r k * ((‖z‖/gauge r σ z)*(s*chordMode D k x z u))^2) ≤
      chordCost D s:=by
  have h:=gauge_pos hr hs z
  have l:=grow_one σ z
  have j:=angle_pos D
  have j₀:0≤angleCost D*(σ/r^3):=by positivity
  have a:‖z‖^2*(∑ k∈F,band D r z k)≤angleCost D*(gauge r σ z)^2:=by
    apply (angle D hr r1 hs hσ z F).trans
    rw [gauge,mul_pow,sq_sqrt (by positivity),←mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ l (by decide)) j₀
  simp_rw [mul_pow (‖z‖/gauge r σ z),mul_left_comm (heatVariance D r _)
      ((‖z‖/gauge r σ z)^2) _,←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _=>oscillator D hr s x z u k))
    (sq_nonneg _)).trans
  rw [←Finset.mul_sum,chordCost]
  convert mul_le_mul_of_nonneg_left a (by positivity:0≤18*s^2/gauge r σ z^2) using 1
  · ring
  · field_simp


end UV.CriticalWilson

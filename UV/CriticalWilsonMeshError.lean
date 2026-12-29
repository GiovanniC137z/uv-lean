import UV.CriticalWilsonPopulation

/-! Bounds for the interpolation errors on the two depth scales and for the quadratic displacement weight on adjacent mesh points. -/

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
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical
open UV.RelativeSoft.Chord
variable {A:V→V} {W R σ:ℝ}

variable {L:ℕ} (hL:24≤L)
include hr r1 hL in
theorem mesh_small :r^L≤r^12:=pow_le_pow_of_le_one hr.le r1 (by omega)
include hr r1 hL in
theorem mesh_pay (p:0≤W) {x y z w:V} (a:‖x-y‖≤2*r^L) (b:‖z-w‖≤2*r^L)
    (c:‖z‖≤1/r^12):
    ‖z-w‖*(W/r^12)+‖z‖*((W/r^12)*(‖x-y‖+‖z-w‖))≤6*W:=by
  have e:‖z-w‖*(W/r^12)≤2*W:=by
    apply (mul_le_mul_of_nonneg_right (b.trans
      (mul_le_mul_of_nonneg_left (mesh_small hr r1 hL) (by norm_num))) (by positivity)).trans_eq
    field_simp
  have m:r^L≤r^12*r^12:=(pow_le_pow_of_le_one hr.le r1 hL).trans_eq (pow_add r 12 12)
  have h:‖x-y‖+‖z-w‖≤4*(r^12*r^12):=by linarith only [a,b,m]
  have l:‖z‖*((W/r^12)*(‖x-y‖+‖z-w‖))≤4*W:=by
    apply (mul_le_mul c (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
      (by positivity)).trans_eq
    field_simp
  linarith only [e,l]

theorem grow_near (hs:0<σ) {z w:V} (b:‖z-w‖≤2*σ):grow σ w≤9*grow σ z:=by
  have h:‖w‖/σ≤‖z‖/σ+2:=by
    have l:=norm_sub_norm_le w z
    rw [norm_sub_rev] at l
    field_simp
    linarith only [b,l]
  unfold grow
  nlinarith only [pow_le_pow_left₀ (by positivity) h 2,sq_nonneg (‖z‖/σ-1),sq_nonneg (‖z‖/σ)]

theorem grow_far (hs:0<σ) (hσ:σ≤1) {z:V} (w:0≤W) (a:‖z‖≤‖z‖^2*r^12) (hr':0<r):
    ‖z‖*(W/r^12) ≤ W*grow σ z:=by
  have l:‖z‖≤‖z‖/σ:=le_div_iff₀ hs |>.mpr <| mul_le_of_le_one_right (norm_nonneg _) hσ
  apply (mul_le_mul_of_nonneg_right a (by positivity:0≤W/r^12)).trans
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity:r^12≠0),mul_comm]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) l 2).trans
    (le_add_of_nonneg_left zero_le_one)) w


end UV.CriticalWilson

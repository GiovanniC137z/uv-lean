import UV.CriticalWilsonCoarse

/-! Interpolation error in a differentiated chord, with no division by the displacement near coincident endpoints. -/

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

variable (a:Coarse A R) (x z y w:V) (u:UnitVector V) (j:Fin 4)

include a in
theorem bend_le:|bend A x z u j|≤R:=by
  rw [bend,←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=R) _).trans (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_mul,Real.norm_of_nonneg ht.1.le]
  apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
  apply (PiLp.norm_apply_le _ _).trans
  apply ((fderiv ℝ A _).le_opNorm _).trans
  rw [u.property,mul_one]
  exact a.first _

include a in
theorem bend_dif:|bend A x z u j-bend A y w u j|≤R*(‖x-y‖+‖z-w‖):=by
  rw [bend,bend,←intervalIntegral.integral_sub ((a.path_cont x z u j).intervalIntegrable _ _)
    ((a.path_cont y w u j).intervalIntegrable _ _),←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=R*(‖x-y‖+‖z-w‖)) _).trans (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [←mul_sub,norm_mul,Real.norm_of_nonneg ht.1.le]
  apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
  let T:=fderiv ℝ A (x+t • z)-fderiv ℝ A (y+t • w)
  change ‖(T u.val) j‖≤_
  apply (PiLp.norm_apply_le _ _).trans
  apply (T.le_opNorm _).trans
  rw [u.property,mul_one]
  apply (a.dlip _ _).trans
  apply mul_le_mul_of_nonneg_left _ a.nn
  rw [show x+t • z-(y+t • w)=x-y+t • (z-w) by rw [smul_sub];abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg ht.1.le]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)

include a in
theorem bend_compare:
    ‖z‖*|bend A x z u j|≤ ‖w‖*|bend A y w u j| +‖z-w‖*R+‖z‖*(R*(‖x-y‖+‖z-w‖)):=by
  have l:=bend_dif a x z y w u j
  have p:=bend_le a y w u j
  have d:|bend A x z u j|≤|bend A y w u j| +R*(‖x-y‖+‖z-w‖):=by
    linarith only [(le_abs_self (|bend A x z u j| -|bend A y w u j|)).trans
      ((abs_abs_sub_abs_le _ _).trans l)]
  have q:=mul_le_mul_of_nonneg_right (norm_sub_norm_le z w) (abs_nonneg (bend A y w u j))
  linarith only [q,mul_le_mul_of_nonneg_left d (norm_nonneg z),
    mul_le_mul_of_nonneg_left p (norm_nonneg (z-w))]


end UV.CriticalWilson

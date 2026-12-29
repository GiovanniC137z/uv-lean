import UV.RelativisticFlightTowerCollar

/-! Matrix elements of the angular character in the real radial eigenbasis, and the two actual heat transfers flanking it. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Collar
variable (C:Collar)

def overlap (i j:Level):=∫ r in (0:ℝ)..1,C.f i r*C.f j r
theorem overlap_one (i j:Level):|C.overlap i j|≤1:=by
  have a (x y:Level):IntervalIntegrable (fun t=>C.f x t*C.f y t) volume 0 1:=
    ((C.c x).mul (C.c y)).intervalIntegrable_of_Icc zero_le_one
  have b (x:Level):(∫ t in (0:ℝ)..1,C.f x t*C.f x t)=1:=
    (C.orth x.1 x.2 x.2).trans (if_pos rfl)
  have u:=(a i i).add (a j j)
  have d:(∫ t in (0:ℝ)..1,2*|C.f i t*C.f j t|)≤2:=by
    refine (intervalIntegral.integral_mono_on zero_le_one ((a i j).abs.const_mul 2) u ?_).trans_eq ?_
    · intro t _
      dsimp only
      rw [abs_mul]
      nlinarith [sq_abs (C.f i t),sq_abs (C.f j t),sq_nonneg (|C.f i t|-|C.f j t|)]
    rw [intervalIntegral.integral_add (a i i) (a j j),b,b];norm_num
  rw [intervalIntegral.integral_const_mul] at d
  unfold overlap
  rw [←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  simpa only [Real.norm_eq_abs] using
    (show (∫ t in (0:ℝ)..1,|C.f i t*C.f j t|)≤1 by linarith)

def turn (l:ℤ) (i j:Level):ℝ:=if i.1=j.1+l then C.overlap i j else 0
theorem turn_cap (l:ℤ) (i j:Level):|C.turn l i j|≤1:=by
  unfold turn;split
  · exact C.overlap_one i j
  simp

def transfer (a:ℝ) (i:Level):=exp (-√a*C.level i)
def character (l:ℤ) (a:ℝ) (i j:Level):=C.transfer a i*C.turn l i j*C.transfer a j
theorem character_c (l:ℤ) (i j:Level):Continuous (fun a=>C.character l a i j):=by
  unfold character transfer;fun_prop

end Collar
end Tower
end Model
end UV.OpticalMoment

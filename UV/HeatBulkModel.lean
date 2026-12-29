import UV.HeatBulkDetectorPoint
import UV.PhotonLimitLinearLimit

/-! Single fixed real-charge model. Only the physical period varies in extraction. The fourth-moment allowance on point detectors is independent of the period. -/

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

structure Box where
  R:ℝ
  big:1≤R

def Box.pos (B:Box):0<B.R:=zero_lt_one.trans_le B.big
def Large (t:ℕ→Box):Prop:=Tendsto (fun n=>(t n).R) atTop atTop

structure Model where
  a:ℝ
  m:ℝ
  e:ℝ
  ha:0<a
  hm:0<m
  r:ℝ
  c:ℝ
  reg:Regime a hm e r c

namespace Model
variable (M:Model) (B:Box)
def δ:=weak M.a M.hm M.e
theorem small:M.δ<1:=M.reg.weak_charge.trans_lt (by norm_num)
theorem nn:0≤M.δ:=weak_nn M.hm _
def W:=density B.pos B.big M.ha M.m M.e
abbrev law:Law:=(M.W B).law
def A:Input→ₗ[ℝ](M.law B).H:=photon B.pos B.big M.ha M.m M.e
theorem cmp:Maxwell (M.law B) M.δ (M.A B):=
  Detector.comparison B.pos B.big M.ha M.hm M.e M.small
def T:Input→L[ℝ](M.law B).H:=(M.A B).mkContinuous (slope M.δ) ((M.cmp B).le M.small)
def price:=slope M.δ*size
theorem price_nn:0≤M.price:=mul_nonneg (slope_pos M.small).le size_nn
def atBox (x v:V):=(M.A B) (point B.pos x v)

theorem at_bound (x v:V):‖M.atBox B x v‖≤M.price*‖v‖:=
  ((M.cmp B).le M.small _).trans ((mul_le_mul_of_nonneg_left (norm_point B.pos B.big x v)
    (slope_pos M.small).le).trans_eq (mul_assoc ..).symm)

theorem at_dist (x y v w:V):
    dist (M.atBox B x v) (M.atBox B y w)≤M.price*(dist x y*‖v‖+dist v w):=
  ((M.cmp B).dist (f:=M.A B) M.small _ _).trans ((mul_le_mul_of_nonneg_left
    (joint_dist B.pos B.big x y v w) (slope_pos M.small).le).trans_eq (mul_assoc ..).symm)

theorem tail (x v:V):
    Tail (M.law B) (M.atBox B x v) (PhotonLimit.allowance M.δ ((size*‖v‖)^2)):=by
  apply (uniform_moment B.pos B.big M.ha M.hm M.e (point B.pos x v) M.small).tail (PhotonLimit.allowance_pos ..)
  have h:=sub_pos.mpr M.small
  have d:=norm_point B.pos B.big x v
  rw [PhotonLimit.allowance,Real.sq_sqrt (by unfold risk;positivity)]
  change risk M.δ _≤_
  unfold risk
  gcongr

end Model
end Volume
end UV.HeatBulk

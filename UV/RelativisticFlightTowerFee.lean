import UV.RelativisticFlightTowerRoof

/-! Accounting for all Fourier labels. Joining two diagrams keeps both multisets, takes the smaller available gain, and multiplies the constants. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

structure Fee (n:ℕ) where
  coeff:ℝ
  nn:0≤coeff
  left:List (Fin n)
  right:List (Fin n)
  gain:ℝ
  pos:0<gain

namespace Fee

def scalar (x:ℝ) (p:0≤x):Fee n:=⟨x,p,[],[],1,one_pos⟩
def empty:Fee n:=scalar 1 zero_le_one

def join (P Q:Fee n):Fee n:=
  ⟨P.coeff*Q.coeff,mul_nonneg P.nn Q.nn,P.left++Q.left,P.right++Q.right,
   min P.gain Q.gain,lt_min P.pos Q.pos⟩

theorem both {P Q:Fee n} {a:ℝ} (h:a≤(P.join Q).gain):
    a≤P.gain ∧ a≤Q.gain:=le_min_iff.mp h

def subtotal (a:ℝ) (z:Modes Photon n) (l:List (Fin n)):=(l.map fun i=>cover M a (z i)).prod
def due (P:Fee n) (M:Model) (a:ℝ) (z:Modes Photon n):=
  P.coeff*subtotal M a z P.left*subtotal M a z P.right

variable (P Q:Fee n) (a:ℝ) (z:Modes Photon n)
theorem subtotal_nn (l:List (Fin n)):0≤subtotal M a z l:=by
  induction l with
  | nil=>exact zero_le_one
  | cons i l ih=>exact mul_nonneg (roof_nn ..) ih

theorem paid:0≤P.due M a z:=
  mul_nonneg (mul_nonneg P.nn (subtotal_nn ..)) (subtotal_nn ..)

theorem flat (x:ℝ) (p:0≤x):(scalar x p).due M a z=x:=by simp [scalar,due,subtotal]
theorem zero_ends:empty.due M a z=1:=flat M a z 1 zero_le_one

theorem combine:(P.join Q).due M a z=P.due M a z*Q.due M a z:=by
  simp only [due,subtotal,join,List.map_append,List.prod_append]
  ring

def count (d:M.FlightEnd n) (x g:ℝ) (p:0≤x) (q:0<g):Fee n:=
  ⟨x,p,if d.right then [] else [d.i],if d.right then [d.i] else [],g,q⟩

theorem single (d:M.FlightEnd n) (x g:ℝ) (p:0≤x) (q:0<g):
    (count M d x g p q).due M a z=x*cover M a (z d.i):=by
  cases e:d.right <;> simp [due,subtotal,count,e]
end Fee

end Visits
end Tower
end Model
end UV.OpticalMoment

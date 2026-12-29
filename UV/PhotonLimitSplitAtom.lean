import UV.PhotonLimitSplitGate
import UV.PhotonLimitSplitOsc

/-! Elementary covariances for both the transverse and scalar channels in one cut chart. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join

abbrev Pack:=Signal × Signal × Signal × Signal
def loc (c:ℝ) (b:Bool) (s:ℝ):ℝ:=if b then c+s else c-s
def sideOf (c t:ℝ):Bool:=decide (c<t)

theorem place (c t:ℝ):loc c (sideOf c t) |t-c|=t:=by
  rcases le_or_gt t c with h|h
  · simp [loc,sideOf,not_lt.mpr h,abs_of_nonpos (sub_nonpos.mpr h)]
  simp [loc,sideOf,h,abs_of_pos (sub_pos.mpr h)]

def expand (u z x:Signal) (b:Bool):Pack:=(u,z,if b then 0 else x,if b then x else 0)
def Alike (v w:Pack):Prop:=
  ⟪v.1,w.1⟫=⟪v.2.1,w.2.1⟫+⟪v.2.2.1,w.2.2.1⟫+⟪v.2.2.2,w.2.2.2⟫

variable {k:ℝ} (hk:0<k) (c:ℝ)
def atom (j:Option (Fin 3)) (b:Bool) (s:ℝ):Pack:=
  match j with
  | none=>expand (gate c (loc c b s)) 0 (flipGate s) b
  | some _=>expand (source hk (loc c b s)) (spine hk s) (fresh hk s) b

theorem atom_pair (j:Option (Fin 3)) (b d:Bool) (s t:ℝ) (p:0≤s) (q:0≤t):
    Alike (atom hk c j b s) (atom hk c j d t):=by
  have e:|(c-s)-(c-t)|=|s-t|:=by rw [show c-s-(c-t)= -(s-t) by ring,abs_neg]
  have f:|(c-s)-(c+t)|=s+t:=by rw [show c-s-(c+t)= -(s+t) by ring,abs_neg,
    abs_of_nonneg (add_nonneg p q)]
  have g:|(c+s)-(c-t)|=s+t:=by rw [show c+s-(c-t)=s+t by ring,abs_of_nonneg (add_nonneg p q)]
  have l:|(c+s)-(c+t)|=|s-t|:=by rw [show c+s-(c+t)=s-t by ring]
  cases j <;> cases b <;> cases d <;>
    simp only [Alike,atom,loc,expand,if_true,Bool.false_eq_true,if_false,inner_zero_left,
      inner_zero_right,overlap,e,f,g,l,flip_pair p q,green,add_zero,zero_add,
      spine_dot,show c-s-c= -s by ring,show c-t-c= -t by ring,
      add_sub_cancel_left,abs_neg,abs_of_nonneg p,abs_of_nonneg q,sub_self,zero_div] <;>
    simpa only [spine_dot] using (fresh_dot hk p q).symm

end Join
end UV.PhotonLimit

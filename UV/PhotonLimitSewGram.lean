import UV.PhotonLimitSplitTrace
import UV.PhotonLimitSplitLimit
import UV.PhotonLimitCutPositiveDet
import UV.PhotonLimitReceiver

/-! Positive reflected matrices of cut samples with arbitrary complex Weyl insertions and unequal interaction times. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

open Sew
variable {I:Type} [Fintype I] (u:I→ℝ) (b:∀ i,0≤u i) (F:I→Face S)
  (V:I→I→Deck) (e:∀ i j n z x y,emit n (V i j) (z,x,y)=
    (F i).hear n z x-(F j).hear n z y)

def paired (u v:ℝ) (A B:Face S):ℂ:=
  S.raw (width u v) (A.diff B (splitTime u v))

def kernel (n:ℕ) (z:Sample) (i j:I) (x:Sample × Sample):ℂ:=
  S.cooked (splitTime (u i) (u j)) (width (u i) (u j)) (V i j) n (z,x)

include b e
theorem at_cut (n:ℕ) (z:Sample) (x:I→Sample):
    Good (fun i j=>S.kernel u V n z i j (x i,x j)):=by
  let d:=panels n
  let A:=fun i j=>scenery S.pos S.a (splitTime (u i) (u j)) d (z,x i,x j)
  have a:Aligned u A:=by
    constructor
    · intro i j t h
      have r:=match_half S.pos S.a (splitTime (u i) (u j)) d z h (x i) (x j) false
      simpa only [A,splitTime,sub_self,zero_div,loc,Bool.false_eq_true,if_false] using r
    · intro i j t h
      have r:=match_half S.pos S.a (splitTime (u i) (u j)) d z h (x i) (x j) true
      simpa only [A,splitTime,sub_self,zero_div,loc,if_true] using r
  have h:=(determinant_good S.hr S.hs S.q S.g u A b a S.hg).mul
    (fun i=>character ((F i).hear n z (x i)))
  convert h using 1
  funext i j
  rw [kernel,cook_eq,e,mul_comm]
  rw [sub_eq_add_neg,char_plus]
  simp only [A,d,character,Complex.ofReal_neg,neg_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

end Cell
end UV.PhotonLimit

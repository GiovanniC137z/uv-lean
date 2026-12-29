import UV.OpticalEndpointArbitraryJets
import UV.ContinueTwoBandFourierRankOne

/-! Schur reduction with both independent off-diagonal entries. The product expansion includes their cross term. The reconstructed inverse is two-sided. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.ExpandedFredholm
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Terms
variable (A B:Terms H)

open SlabKernel
variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ H) (U V:H→L[ℂ]H)
  (hU:Summable (fun i=>‖U (b i)‖^2)) (hV:Summable (fun i=>‖V (b i)‖^2))

def fold (h:Summable (fun i=>‖U (b i)‖^2)) (k:Summable (fun i=>‖V (b i)‖^2)) : Terms H where
  I:=I
  v i:=V.adjoint (b i)
  u i:=U (b i)
  cost:=(nuclear_product b V U k h).1

omit [DecidableEq I] in
theorem product_sum (h:Summable (fun i=>‖U (b i)‖^2)) (k:Summable (fun i=>‖V (b i)‖^2)) :
    nuclearOperator (fun i=>V.adjoint (b i)) (fun i=>U (b i))=U*V :=
  (nuclear_product b V U k h).2.tsum_eq

theorem fold_op : (fold b U V hU hV).op=U*V := product_sum b U V hU hV

def perturb (P Q:H→L[ℂ]H) (hp:Summable (fun i=>‖P (b i)‖^2))
    (hq:Summable (fun i=>‖Q (b i)‖^2)) (hu:Summable (fun i=>‖U (b i)‖^2))
    (hv:Summable (fun i=>‖V (b i)‖^2)) :=
  (fold b P V hp hv).plus ((fold b U Q hu hq).plus (fold b P Q hp hq))

theorem perturbed (P Q:H→L[ℂ]H) (hp:Summable (fun i=>‖P (b i)‖^2))
    (hq:Summable (fun i=>‖Q (b i)‖^2)) :
    ((fold b U V hU hV).plus (perturb b U V P Q hp hq hU hV)).op=(U+P)*(V+Q) := by
  simp only [perturb,plus_op,fold_op,add_mul,mul_add]
  abel

def slots (p:H × H):H × H := (p.1+U p.2,p.2+V p.1)
def solve (p:H × H):H × H :=
  let x:=A.res (p.1-U p.2)
  (x,p.2-V x)

omit [CompleteSpace H] in
theorem dressed_slots (hop:A.op=U*V) (h:A.live) :
    Function.LeftInverse (A.solve U V) (slots U V) ∧
    Function.RightInverse (A.solve U V) (slots U V) := by
  constructor
  · rintro ⟨f,g⟩
    have e:=DFunLike.congr_fun (A.left_inverse h) f
    rw [hop] at e
    change A.res (f-U (V f))=f at e
    simp only [slots,solve,map_add,show f+U g-(U g+U (V f))=f-U (V f) by abel,e]
    simp
  · rintro ⟨f,g⟩
    have e:=DFunLike.congr_fun (A.right h) (f-U g)
    rw [hop] at e
    change A.res (f-U g)-U (V (A.res (f-U g)))=f-U g at e
    simp only [slots,solve,sub_add_cancel,Prod.mk.injEq,and_true]
    rw [map_sub U,←add_sub_assoc,add_sub_right_comm, e,sub_add_cancel]

end Terms

end AllStrength

end UV.OpticalMoment

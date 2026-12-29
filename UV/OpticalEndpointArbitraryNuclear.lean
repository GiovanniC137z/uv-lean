import UV.OpticalEndpointArbitraryUnion

/-! Absolute rank-one expansions, their direct sums and left multiplication. Equality of the induced bounded operators suffices for equality of determinants. -/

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

structure Terms (H:Type) [NormedAddCommGroup H] where
  I:Type
  [de:DecidableEq I]
  v:I→H
  u:I→H
  cost:Summable (fun i=>‖v i‖*‖u i‖)
attribute [instance] Terms.de

namespace Terms
variable (A B:Terms H)

def op:=nuclearOperator A.v A.u
def det:=schurNuclearDet A.v A.u
def tr:=∑' i,⟪A.v i,A.u i⟫
def weight:=∑' i,‖A.v i‖*‖A.u i‖

omit [CompleteSpace H] in
theorem trace_abs : Summable (fun i=>‖⟪A.v i,A.u i⟫‖) :=
  A.cost.of_nonneg_of_le (fun _=>norm_nonneg _) fun _=>norm_inner_le_norm _ _

theorem ext_det (h:A.op=B.op) : A.det=B.det :=
  nuclear_det_congr_operator _ _ _ _ A.cost B.cost h

def plus : Terms H where
  I:=A.I ⊕ B.I
  v:=Sum.elim A.v B.v
  u:=Sum.elim A.u B.u
  cost:=union_summable _ _ _ _ A.cost B.cost

theorem plus_op : (A.plus B).op=A.op+B.op:=union_operator _ _ _ _ A.cost B.cost

omit [CompleteSpace H] in
theorem plus_tr : (A.plus B).tr=A.tr+B.tr :=
  Summable.tsum_sum (f:=fun i=>⟪(A.plus B).v i,(A.plus B).u i⟫)
    A.trace_abs.of_norm B.trace_abs.of_norm

def left (R:H→L[ℂ] H) : Terms H where
  I:=A.I
  v:=A.v
  u i:=R (A.u i)
  cost:=nuclear_map_summable R _ _ A.cost

theorem left_op (R:H→L[ℂ] H) : (A.left R).op=R*A.op :=
  nuclear_operator_map_left R _ _ A.cost

theorem relative (R:H→L[ℂ] H) (h:(1-A.op)*R=1) :
    (A.plus B).det=A.det*(B.left R).det := by
  refine add_perturbation _ _ _ _ A.cost B.cost R ?_
  intro x
  exact DFunLike.congr_fun h x

def scaled (z:ℂ) := A.left (z • (1:H→L[ℂ] H))

theorem scaled_op (z:ℂ) : (A.scaled z).op=z • A.op := by
  rw [scaled,left_op,smul_mul_assoc,one_mul]

omit [CompleteSpace H] in
theorem scaled_det (z:ℂ) : (A.scaled z).det=schurNuclearDet A.v (fun i=>z • A.u i) := rfl

theorem change (R:H→L[ℂ] H) (h:(1-A.op)*R=1) (z:ℂ) :
    (A.plus (B.scaled z)).det=A.det*((B.left R).scaled z).det := by
  rw [relative A _ R h]
  apply congrArg (A.det*·)
  apply ext_det
  rw [left_op,scaled_op,scaled_op,left_op,mul_smul_comm]

end Terms

end AllStrength

end UV.OpticalMoment

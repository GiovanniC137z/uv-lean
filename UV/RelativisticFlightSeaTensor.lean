import UV.RelativisticFlightSeaCone

/-! Independent charged channels share the polar history. The nonempty terms of a finite product are positive after testing against arbitrary half-path amplitudes. -/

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
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
variable {F G:M.History→ℂ} {A B:M.half.History→ℝ}

def backed (F:M.History→ℂ):=M.reflGood F ∧ ∃ A,M.halfPrice F A
theorem backed_one:M.backed (fun _=>1):=⟨M.refl_one,_,M.one_price⟩
theorem backed_zero:M.backed (fun _=>0):=by
  refine ⟨?_,fun _=>0,measurable_const,fun _=>le_rfl,fun _=>by simp⟩
  refine ⟨measurable_const,fun f _ _=>?_⟩
  simp [tested,positive]

theorem backed_add (a:M.backed F) (b:M.backed G):M.backed (fun q=>F q+G q):=by
  obtain ⟨f,A,p⟩:=a
  obtain ⟨g,B,r⟩:=b
  have v (x):0≤A x+B x:=add_nonneg (p.2.1 x) (r.2.1 x)
  have l:=M.refl_sum (Finset.univ:Finset Bool) (fun i=>if i then F else G)
    (fun i=>if i then A else B) (by intro i _; cases i;exact g;exact f)
    (by intro i _; cases i;exact r;exact p)
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] at l
  refine ⟨l,fun x=>A x+B x,p.1.add r.1,v,fun q=>?_⟩
  apply (norm_add_le ..).trans
  apply (add_le_add (p.2.2 q) (r.2.2 q)).trans
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (r.2.1 _)) (p.2.1 _))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (p.2.1 _)) (r.2.1 _))

theorem backed_product {I:Type} (U:I→M.History→ℂ)
    (h:∀ i,M.preserves (fun q=>U i q-1) ∧ ∃ A,M.halfPrice (fun q=>U i q-1) A) (s:Finset I):
    M.backed (fun q=>(∏ i∈s,U i q)-1):=by
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.prod_empty,sub_self] using M.backed_zero
  | @insert i s u ih=>
    let R:=fun q=>∏ k∈s,U k q
    have v:M.backed R:=by simpa only [sub_add_cancel] using M.backed_add ih M.backed_one
    obtain ⟨p,A,l⟩:=h i
    obtain ⟨g,B,b⟩:=v
    have t:M.backed (fun q=>(U i q-1)*R q):=⟨p g b,_,M.mul_price l b⟩
    have w:(fun q=>(∏ k∈insert i s,U k q)-1)=fun q=>(U i q-1)*R q+(R q-1):=by
      funext q; rw [Finset.prod_insert u]; unfold R;ring
    rw [w]
    exact M.backed_add t ih

end Model

end UV.OpticalMoment

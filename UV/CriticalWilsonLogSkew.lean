import UV.CriticalWilsonLogModule

/-! Every skew-adjoint Hilbert–Schmidt table has an everywhere-defined resolvent contraction on the physical Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


def Skew (a : HSKernel I) : Prop := star (op a) = -op a

def R (a : HSKernel I) := Ring.inverse (1+op a)

variable {a b : HSKernel I}

theorem Skew.dag (h : Skew a) : dagger a = -a := by
  apply injective
  rw [dagger_op,map_neg]
  exact h

theorem skew_entries (h : ∀ i j, a (i,j) = -conj (a (j,i))) : Skew a := by
  have d : dagger a = -a := by
    ext ⟨i,j⟩
    change conj (a (j,i)) = -a (i,j)
    rw [h i j,neg_neg]
  change (op a).adjoint = _
  rw [←dagger_op,d,map_neg]

theorem Skew.line (h : Skew a) (k : Skew b) (t : ℝ) : Skew (a+t • b) := by
  have s := h.dag
  have d := k.dag
  apply skew_entries
  intro i j
  have u := congrArg (fun c : HSKernel I => c (j,i)) s
  have v := congrArg (fun c : HSKernel I => c (j,i)) d
  change conj (a (i,j)) = -a (j,i) at u
  change conj (b (i,j)) = -b (j,i) at v
  change a (i,j) + t • b (i,j) = -conj (a (j,i)+t • b (j,i))
  rw [← neg_eq_iff_eq_neg.mpr u,←neg_eq_iff_eq_neg.mpr v]
  simp [add_comm]

theorem Skew.unit (h : Skew a) : IsUnit (1+op a) ∧ ‖R a‖ ≤ 1 := by
  have d : (op a).adjoint = -op a := h
  let S := massiveInverse zero_lt_one d
  have l : massShift 1 (op a) = 1+op a := by
    rw [massShift,Complex.ofReal_one,one_smul]
    rfl
  have u : S*(1+op a) = 1 := by
    rw [←l]
    exact ContinuousLinearMap.ext fun x => (inverse_identities zero_lt_one d x).1
  have w : (1+op a)*S = 1 := by
    rw [←l]
    exact ContinuousLinearMap.ext fun x => (inverse_identities zero_lt_one d x).2
  let e : (Op I)ˣ := ⟨1+op a,S,w,u⟩
  refine ⟨e.isUnit,?_⟩
  change ‖Ring.inverse (e : Op I)‖ ≤ 1
  rw [Ring.inverse_unit]
  simpa only [inv_one] using inverse_bound zero_lt_one d

theorem Skew.left (h : Skew a) : R a * (1+op a) = 1 :=
  Ring.inverse_mul_cancel _ h.unit.1

theorem Skew.right (h : Skew a) : (1+op a) * R a = 1 :=
  Ring.mul_inverse_cancel _ h.unit.1


end UV.CriticalWilson.LogDeficit

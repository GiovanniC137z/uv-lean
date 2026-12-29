import UV.OpticalEndpointFormTensor

/-! Normalized Hermite modes indexed by all finitely supported photon occupations. Products with additional vacuum factors represent the same vector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.RootMagnetic UV.SlabPhoton ProbabilityTheory
namespace Band
namespace Oscillator
variable {I:Type} [DecidableEq I]

def mode:HilbertBasis ℕ ℂ One:=root_gaussian_basis_exists.choose
theorem vacuum_ae:⇑(mode 0) =ᵐ[openingGaussianLaw] fun _=>(1:ℂ):=by
  have h:=root_gaussian_basis_exists.choose_spec 0
  simpa only [mode,rootHermite_zero,Polynomial.eval_one,Complex.ofReal_one,factorialRoot,
    Nat.factorial_zero,Nat.cast_one,sqrt_one,one_mul] using h

omit [DecidableEq I] in
theorem coordinate (i:I) {f g:ℝ→ℂ} (h:f =ᵐ[openingGaussianLaw] g):
    (fun x:I→ℝ=>f (x i)) =ᵐ[white I] fun x=>g (x i):=
  (measurePreserving_eval_infinitePi (fun _:I=>openingGaussianLaw) i).quasiMeasurePreserving.ae_eq_comp h

def vector (k:I→₀ℕ):Field I:=tensor k.support (fun i=>mode (k i))
omit [DecidableEq I] in
theorem pad (s:Finset I) (k:I→₀ℕ) (h:k.support⊆s):
    vector k=tensor s (fun i=>mode (k i)):=by
  have a:∀ᵐ x ∂white I,∀ i∈s,mode 0 (x i)=1:=
    (eventually_all_finset s).mpr fun i _=>coordinate i vacuum_ae
  apply Lp.ext
  filter_upwards [a,tensor_ae s (fun i=>mode (k i)),tensor_ae k.support (fun i=>mode (k i))] with x m b c
  rw [vector,b,c]
  apply Finset.prod_subset h
  intro i hi l
  rw [Finsupp.notMem_support_iff.mp l,m i hi]

theorem vector_orthonormal: Orthonormal ℂ (vector (I:=I)):=by
  classical
  refine orthonormal_iff_ite.mpr fun k l=>?_
  let F:=k.support ∪ l.support
  rw [pad F k Finset.subset_union_left,pad F l Finset.subset_union_right,tensor_pair]
  by_cases e:k=l
  · subst l;simp [orthonormal_iff_ite.mp mode.orthonormal]
  rw [if_neg e]
  obtain ⟨i,h⟩:∃ i,k i≠l i:=not_forall.mp fun g=>e (Finsupp.ext g)
  have a:i∈F:=by
    by_contra z
    simp only [F,Finset.mem_union,not_or] at z
    exact h ((Finsupp.notMem_support_iff.mp z.1).trans (Finsupp.notMem_support_iff.mp z.2).symm)
  exact Finset.prod_eq_zero a (by rw [orthonormal_iff_ite.mp mode.orthonormal,if_neg h])

theorem box_modes (s:Finset I) (k:I→ℕ):
    ∃ l:I→₀ℕ,tensor s (fun i=>mode (k i))=vector l:=by
  let l:=Finsupp.indicator s (fun i _=>k i)
  refine ⟨l,?_⟩
  rw [pad s l (Finsupp.support_indicator_subset s (fun i _=>k i))]
  apply Lp.ext
  filter_upwards [tensor_ae s (fun i=>mode (k i)),tensor_ae s (fun i=>mode (l i))] with x a b
  rw [a,b]
  exact Finset.prod_congr rfl fun i hi=>by simp [l,Finsupp.indicator_apply,hi]

end Oscillator
end Band

end UV.WilsonForm

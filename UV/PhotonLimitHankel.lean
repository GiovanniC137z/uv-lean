import UV.PhotonLimitSequence

/-! A bounded positive time-reflection kernel has positive finite differences of every order. Positivity is tested on every finite collection. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {I:Type} [Fintype I]

def quad (F:ℝ→ℝ) (t w:I→ℝ) (s:ℝ):=∑ i,∑ j,w i*w j*F (t i+t j+s)

structure Hankel (F:ℝ→ℝ):Prop where
  bounded:∃ M,∀ t,0≤t→|F t|≤M
  form:∀ {I:Type} [Fintype I] (t w:I→ℝ), (∀ i,0≤t i)→0≤quad F t w 0

namespace Hankel
variable {F:ℝ→ℝ} (h:Hankel F) (t w:I→ℝ) (p:∀ i,0≤t i)

include h
theorem single {s:ℝ} (l:0≤s):0≤F s:=by
  have e:=h.form (fun _:Unit=>s/2) (fun _=>1) (fun _=>by linarith)
  simpa [quad,add_self_div_two] using e

include p
theorem bounded_quad:∃ C,∀ x,0≤x→quad F t w x≤C:=by
  obtain ⟨M,u⟩:=h.bounded
  refine ⟨∑ i,∑ j,|w i*w j| *M,?_⟩
  intro x a
  refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (u _ (by linarith [p i,p j])) (abs_nonneg _)

theorem midpoint (x y:ℝ) (l:0≤x) (e:0≤y):2*quad F t w ((x+y)/2)≤
    quad F t w x+quad F t w y:=by
  let a:=fun i:I × Bool=>t i.1+(if i.2 then x else y)/2
  let b:=fun i:I × Bool=>if i.2 then w i.1 else -w i.1
  have q:∀ i,0≤a i:=by
    intro i
    dsimp [a]
    split <;> linarith [p i.1]
  have z:=h.form a b q
  rw [←sub_nonneg]
  apply z.trans_eq
  simp only [quad,a,b,Fintype.sum_prod_type,Fintype.sum_bool,if_true,
    Bool.false_eq_true,if_false,add_zero,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  ring_nf

end Hankel
end Spectral
end UV.PhotonLimit

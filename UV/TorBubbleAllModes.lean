import UV.TorBubbleMatrix

/-! Differentiate once before selecting closed momentum pairs. A mode
may carry both an incoming and an outgoing transfer in the same matrix. -/
noncomputable section
open Real Filter Matrix
namespace UV.SoftMass.Torus
variable {K : Type} [Fintype K] [DecidableEq K]

def shift (p : K → DiracMomentum) (L e : ℝ) (i : Fin 4) (Q : DiracMomentum) (a b : K) :=
  if p b = p a + Q then mark L e i (p a) (p b) else 0

def sectionLog (p : K → DiracMomentum) (L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :=
  action (localSpin (fun a => freeDiracSymbol m (p a))) (pack (shift p L e i Q))
    (pack (shift p L e i (-Q)))

def sectionResponse (p : K → DiracMomentum) (L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :=
  deriv (fun s => deriv (sectionLog p L m e i Q s) 0) 0 / ((2*π)^4 : ℝ)

omit [Fintype K] [DecidableEq K] in
theorem spin_pair (p : K → DiracMomentum) (L m e : ℝ) (i : Fin 4)
    (Q : DiracMomentum) (a b : K) :
    ((freeDiracPropagator m (p a) * shift p L e i Q a b) *
      (freeDiracPropagator m (p b) * shift p L e i (-Q) b a)).trace / ((2*π)^4 : ℝ) =
        if p b = p a + Q then (term L m e i Q (p a) : ℂ) else 0 := by
  by_cases h : p b = p a + Q
  · have h' : p a = p b + -Q := by rw [h,add_neg_cancel_right]
    rw [shift,if_pos h,shift,if_pos h',if_pos h,h,term_eq,←mixed_density,mixed]
    simp only [block_mixed]
  rw [if_neg h,shift,if_neg h,mul_zero,zero_mul,trace_zero,zero_div]

theorem all_modes (p : K → DiracMomentum) (L : ℝ) {m : ℝ} (hm : 0<m) (e : ℝ)
    (i : Fin 4) (Q : DiracMomentum) :
    sectionResponse p L m e i Q =
      ∑ a, ∑ b, if p b = p a + Q then (term L m e i Q (p a) : ℂ) else 0 := by
  rw [sectionResponse,sectionLog,affine_mixed (local_inverse m hm p),mul_assoc
    (localSpin (fun a => freeDiracPropagator m (p a))*_),local_mul_pack,local_mul_pack,trace_pack,
    Finset.sum_div]
  simp_rw [Finset.sum_div,spin_pair]

theorem section_formula (p : K → DiracMomentum) (hp : Function.Injective p)
    (L : ℝ) {m : ℝ} (hm : 0<m) (e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    sectionResponse p L m e i Q = ∑ a, if p a+Q ∈ Finset.univ.image p then
        (term L m e i Q (p a):ℂ) else 0 := by
  rw [all_modes p L hm]
  refine Finset.sum_congr rfl ?_
  intro a _
  by_cases hx : p a+Q ∈ Finset.univ.image p
  · rw [if_pos hx]
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hx
    rw [Finset.sum_eq_single b,if_pos h]
    · intro j _ hj
      exact if_neg fun hj' => hj (hp (hj'.trans h.symm))
    simp
  rw [if_neg hx]
  exact Finset.sum_eq_zero fun b _ => if_neg (fun hb => hx (Finset.mem_image.mpr ⟨b,
    Finset.mem_univ _,hb⟩))

end UV.SoftMass.Torus

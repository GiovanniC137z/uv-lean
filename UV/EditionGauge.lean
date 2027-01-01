import UV.EditionOrbit

/-! The charged longitudinal connection on smooth finite gauge tests. -/
noncomputable section
namespace UV.EditionOrbit
open NormedSpace Complex
variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
  [SMulCommClass ℂ ℝ E] [CompleteSpace E]

def gauge (R S : E) (e t : ℝ) :=
  NormedSpace.exp ℝ ((-e) • (I • (R + t • S)))

def generator [StarRing E] (R S : E) (e : ℝ) (f : ℝ → E) :=
  gauge R S e 0 * ((-I) • deriv (fun t => star (gauge R S e t) * f t) 0)

variable [StarRing E] [StarModule ℂ E] [StarModule ℝ E] [ContinuousStar E]
  {R S : E} (hr : star R = R) (hs : star S = S)

omit [CompleteSpace E] in
include hr hs in
theorem adjoint (e t : ℝ) :
    star (gauge R S e t) = NormedSpace.exp ℝ (e • (I • R + t • (I • S))) := by
  simp only [gauge,star_exp,star_smul,star_neg,star_trivial,Complex.star_def,conj_I,star_add,hr,hs,neg_smul,smul_neg,neg_neg,smul_add,smul_comm I t]

include hr hs in
theorem generator_identity (e : ℝ) {f : ℝ → E} (hf : DifferentiableAt ℝ f 0) :
    generator R S e f = (-I) • deriv f 0 + ((-I) • contact (I • R) (I • S) e) * f 0 := by
  let X := I • R
  let Y := I • S
  let U := fun t : ℝ => NormedSpace.exp ℝ (e • (X + t • Y))
  have hd : HasDerivAt (fun t : ℝ => (-e) • (X + t • Y)) ((-e) • Y) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add X).const_smul (-e)
  have hu : DifferentiableAt ℝ U 0 := by
    simpa only [U,VariationFinish.heat,neg_smul,one_smul,neg_neg] using
      (VariationFinish.duhamel hd 1).differentiableAt
  have a : gauge R S e 0 * U 0 = 1 := by
    simp only [gauge,U,X,zero_smul,add_zero,neg_smul]
    rw [←exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,NormedSpace.exp_zero]
  have eq : gauge R S e 0 * deriv U 0 = contact (I • R) (I • S) e := by
    simp only [gauge,zero_smul,add_zero]; rfl
  unfold generator
  simp_rw [adjoint hr hs]
  change gauge R S e 0 * ((-I) • deriv (fun t => U t * f t) 0) = _
  rw [deriv_fun_mul hu hf, mul_smul_comm, mul_add,←mul_assoc,←mul_assoc,
    eq,a,one_mul,smul_add,smul_mul_assoc,add_comm]

omit [StarRing E] [StarModule ℂ E] [StarModule ℝ E] [ContinuousStar E] in
theorem connection (R S : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, |e| ≤ 1 →
      ‖(-I) • contact (I • R) (I • S) e - e • S -
        (e^2/2) • ((-I) • (R*S-S*R))‖ ≤ C * |e|^3 := by
  obtain ⟨C,hp,h⟩ := remainder (I • R) (I • S)
  refine ⟨C,hp, fun e he => ?_⟩
  have a := h e he
  have eq : (I • S)*(I • R) - (I • R)*(I • S) = R*S-S*R := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,I_mul_I,neg_smul,one_smul]
    abel
  rw [eq] at a
  have en (z : E) : ‖(-I) • z‖ = ‖z‖ := by rw [norm_smul,norm_neg,norm_I,one_mul]
  rw [← en,smul_sub,smul_sub,smul_comm (-I) e,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,
    smul_comm (-I) (e^2/2)] at a
  exact a

include hr hs in
theorem expansion (f : ℝ → E) (hf : DifferentiableAt ℝ f 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, |e| ≤ 1 →
      ‖generator R S e f - (-I) • deriv f 0 - (e • S) * f 0 -
        ((e^2/2) • ((-I) • (R*S-S*R))) * f 0‖ ≤ C * |e|^3 := by
  obtain ⟨C,hp,h⟩ := connection R S
  refine ⟨C*‖f 0‖,by positivity, fun e he => ?_⟩
  rw [generator_identity hr hs e hf,add_sub_cancel_left,←sub_mul,←sub_mul,
    mul_right_comm C]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h e he) (norm_nonneg _))

end UV.EditionOrbit

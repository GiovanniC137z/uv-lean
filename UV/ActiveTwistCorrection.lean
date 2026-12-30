import UV.ActiveTwistChain

/-! Mixed change of the actual open inverse for an active source weight. D here denotes the unmodified inverse on the open line. -/
noncomputable section
open NormedSpace Filter
open scoped Topology
namespace UV.ActiveTwist
variable {A U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {X Y D : U → A}


def factor (X : U → A) := raise ((1/2:ℝ) • X)
def changed (X D : U → A) := factor X * D * factor X

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem cancellation (X : U → A) (x : U) :
    let E := exp ℝ (-((1/2:ℝ) • X x))
    factor X x * E=1 ∧ E * factor X x=1 := by
  intro E
  change exp ℝ ((1/2:ℝ) • X x)*E=1 ∧ E*exp ℝ ((1/2:ℝ) • X x)=1
  unfold E
  rw [←exp_add_of_commute (Commute.refl _).neg_right,
    ←exp_add_of_commute (Commute.refl _).neg_left,add_neg_cancel,neg_add_cancel,exp_zero]
  exact ⟨rfl,rfl⟩

/- Write the (possibly unbounded) original generator as a graph, with
everywhere-defined bounded inverse `D`. The graph of E (generator) E has
inverse given by the two-sided positive exponent sandwich. -/
omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem inverse_graph {V : Type*} [AddCommGroup V] [Module A V]
    (X D : U → A) (x : U) (P : V → V → Prop) (h : ∀ z w, P z w ↔ z=D x • w)
    (z w : V) :
    let E := exp ℝ (-((1/2:ℝ) • X x))
    (∃ y, P (E • z) y ∧ E • y=w) ↔ z=changed X D x • w := by
  intro E
  obtain ⟨hL,hR⟩ := cancellation X x
  change factor X x * E = 1 at hL
  change E * factor X x = 1 at hR
  have h1 (a : V) : E • (factor X x • a) = a := by rw [←mul_smul,hR,one_smul]
  have h2 (a : V) : factor X x • (E • a) = a := by rw [←mul_smul,hL,one_smul]
  simp only [changed,Pi.mul_apply,mul_smul,h]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [h2,←hy,h2]
  · intro hz
    exact ⟨factor X x • w,by rw [hz,h1],h1 w⟩

theorem correction {x : U} (hx : ContDiffAt ℝ 2 X x) (dd : ContDiffAt ℝ 2 D x)
    (h0 : X x=0) (hd : fderiv ℝ X x=0) (i j : U) :
    v i (changed X D) x=v i D x ∧
    v j (v i (changed X D)) x-v j (v i D) x=
      (1/2:ℝ) • (v j (v i X) x * D x+D x * v j (v i X) x) := by
  have hh : ContDiffAt ℝ 2 ((1/2:ℝ) • X) x := contDiffAt_const.smul hx
  have he : ((1/2:ℝ) • X) x = 0 := by simp [h0]
  have hm : fderiv ℝ ((1/2:ℝ) • X) x = 0 := by
    rw [fderiv_const_smul_of_field,Pi.smul_apply,hd]
    simp
  obtain ⟨hF,hF',hF''⟩ := exp_hessian hh he hm i j
  have hv (u : U) : v u (factor X) x=0 := by
    rw [v,factor,hF']
    rfl
  have hv2 : v j (v i (factor X)) x=(1/2:ℝ) • v j (v i X) x := by
    rw [factor,hF'']
    have hid (u : U) (F : U → A) : v u ((1/2:ℝ) • F) = (1/2:ℝ) • v u F := by
      funext y
      rw [v,fderiv_const_smul_of_field]
      rfl
    rw [hid,hid];rfl
  have heq : factor X x=1 := by simp [factor,raise,h0]
  change ContDiffAt ℝ 2 (factor X) x at hF
  have hf := hF.differentiableAt (by norm_num)
  have hg := dd.differentiableAt (by norm_num)
  have hc : ContDiffAt ℝ 2 (factor X*D) x := hF.mul dd
  unfold changed
  constructor
  · rw [v_mul (hf.mul hg) hf,v_mul hf hg,hv,heq]
    simp
  · rw [v2_mul hc hF,v2_mul hF dd,hv2,hv,hv,Pi.mul_apply,heq]
    simp only [one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add,smul_mul_assoc,mul_smul_comm,smul_add]
    abel

end UV.ActiveTwist

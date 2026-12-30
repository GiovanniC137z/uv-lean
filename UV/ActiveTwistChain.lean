import UV.ActiveTwistRule

/-! At a source with zero value and zero first variation the exponential preserves the mixed second variation. No commutation is needed. -/
noncomputable section
open NormedSpace Filter
open scoped Topology
namespace UV.ActiveTwist
variable {A U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {X Y D : U → A}


def raise (X : U → A) := fun x => exp ℝ (X x)

theorem exp_hessian {x : U} (hx : ContDiffAt ℝ 2 X x)
    (h0 : X x=0) (hd : fderiv ℝ X x=0) (i j : U) :
    ContDiffAt ℝ 2 (raise X) x ∧
    fderiv ℝ (raise X) x=0 ∧ v j (v i (raise X)) x=v j (v i X) x := by
  have de (y : A) : ContDiffAt ℝ 2 (exp ℝ) y := (exp_analytic y).contDiffAt
  have dx := hx.differentiableAt (by norm_num)
  have he : fderiv ℝ (exp ℝ) (X x) = (1:A →L[ℝ] A) := by
    rw [h0]
    exact hasFDerivAt_exp_zero.fderiv
  refine ⟨(de _).comp x hx,?_,?_⟩
  · change fderiv ℝ ((exp ℝ) ∘ X) x=0
    rw [fderiv_comp _ ((de _).differentiableAt (by norm_num)) dx,hd]
    simp
  let G := fun t => fderiv ℝ (exp ℝ) (X t)
  have hg : DifferentiableAt ℝ G x :=
    (((de _).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).comp x dx
  have h : v i (raise X) =ᶠ[𝓝 x] fun t => G t (v i X t) := by
    filter_upwards [hx.eventually (by norm_num)] with t ht
    change fderiv ℝ ((exp ℝ) ∘ X) t i=_
    rw [fderiv_comp _ ((de _).differentiableAt (by norm_num)) (ht.differentiableAt (by norm_num))]
    rfl
  have hh : v i X x=0 := by rw [v,hd];rfl
  change fderiv ℝ (v i (raise X)) x j=_
  rw [h.fderiv_eq,fderiv_clm_apply hg (v_d hx i),hh,map_zero,add_zero,show G x=1 from he]
  rfl

end UV.ActiveTwist

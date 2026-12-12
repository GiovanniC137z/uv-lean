import UV.NextInclusiveDifference

/-! Change of variables from the normalized S³ polar element to the real chart. -/
noncomputable section
namespace UV.Inclusive.Sphere
open MeasureTheory Real Set Filter

def polar (R r θ : ℝ) :=
  (2/π) * sin θ ^ 2 * (R^2/(R^2+r^2-2*R*r*cos θ))

theorem sphere_polar {R : ℝ} (hr : 0 < R) (r : ℝ) :
    IntegrableOn (polar R r) (Ioo 0 π) ∧
    (∫ θ in Ioo 0 π, polar R r θ) = if r^2 ≤ R^2 then 1 else R^2/r^2 := by
  let f := fun x : ℝ => π/2 - arctan x
  let d := fun x : ℝ => -(1/(1+x^2))
  have im : f '' univ = Ioo 0 π := by
    ext θ
    constructor
    · rintro ⟨x,_,rfl⟩
      obtain ⟨hx,hy⟩ := arctan_mem_Ioo x
      unfold f
      constructor <;> linarith
    · rintro ⟨hl,hr'⟩
      refine ⟨tan (π/2-θ),mem_univ _,?_⟩
      unfold f
      rw [arctan_tan (by linarith) (by linarith)]
      ring
  have hd (x : ℝ) (_ : x ∈ univ) : HasDerivWithinAt f (d x) univ x :=
    ((hasDerivAt_arctan x).const_sub (π/2)).hasDerivWithinAt
  have hi : InjOn f univ := by
    intro x _ y _ h
    unfold f at h
    exact arctan_strictMono.injective (sub_right_inj.mp h)
  have chart : (fun x => |d x| • polar R r (f x)) = green R r := by
    funext x
    unfold d polar f green density axial
    rw [smul_eq_mul,abs_neg,abs_of_pos (by positivity),sin_pi_div_two_sub,cos_pi_div_two_sub,
      cos_arctan,sin_arctan,div_pow,Real.sq_sqrt (by positivity),←mul_div_assoc (2*R*r)]
    ring
  rw [←im,integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hi,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi,
    chart,integrableOn_univ,setIntegral_univ]
  exact sphere hr r

end UV.Inclusive.Sphere

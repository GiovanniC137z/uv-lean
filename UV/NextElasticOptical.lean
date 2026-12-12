import UV.VariationFinishHeat
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Single-polarization conversion on the reconstructed plane.
The two-dimensional generator block is exponentiated before testing
the reference semigroup. Its charged part is allowed to propagate
through states containing any number of photons. -/
noncomputable section
namespace UV.Elastic
open Real MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private theorem orbit (J : H →L[ℝ] H) (x : ℝ → H)
    (hx : ∀ t, HasDerivAt x (J (x t)) t) :
    NormedSpace.exp ℝ J (x 0) = x 1 := by
  let U := fun t : ℝ => NormedSpace.exp ℝ ((1-t) • J)
  have h (t : ℝ) : HasDerivAt (fun v => U v (x v)) 0 t := by
    have hU : HasDerivAt U (-(U t * J)) t := by
      simpa [U,Function.comp_def] using
        (hasDerivAt_exp_smul_const J (1-t)).scomp t ((hasDerivAt_id' t).const_sub 1)
    apply (hU.clm_apply (hx t)).congr_deriv
    simp
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) (fun t _ => h t) intervalIntegrable_const
  simpa [U,NormedSpace.exp_zero] using (sub_eq_zero.mp
    (show U 1 (x 1)-U 0 (x 0) = 0 by rw [←e];simp)).symm

def angle (Z n : ℝ) := arctan (n/√Z)

/-- The generator acts on the incident photon p and its unnormalized
pair row q by the two off-diagonal entries, including the zero-row case. -/
theorem rotation (J : H →L[ℝ] H) {Z : ℝ} (hZ : 0<Z) (p q : H)
    (hp : J p = (angle Z ‖q‖ / ‖q‖) • q)
    (hq : J q = (-(angle Z ‖q‖ * ‖q‖)) • p) :
    √(Z+‖q‖^2) • NormedSpace.exp ℝ J p = √Z • p + q := by
  by_cases hz : q=0
  · subst q
    have h0 : J p = 0 := by simpa using hp
    have e := orbit J (fun _ => p) (fun t => by rw [h0];exact hasDerivAt_const t p)
    simp [e]
  let n := ‖q‖
  have hn : 0<n := norm_pos_iff.mpr hz
  let a := angle Z n
  let x : ℝ → H := fun t => cos (t*a) • p + (sin (t*a)/n) • q
  have hx (t : ℝ) : HasDerivAt x (J (x t)) t := by
    have d := (hasDerivAt_id' t).mul_const a
    apply (((d.cos).smul_const p).add ((d.sin.div_const n).smul_const q)).congr_deriv
    rw [show J (x t) = cos (t*a) • ((a/n) • q) + (sin (t*a)/n) • ((-(a*n)) • p) by
      unfold x;rw [map_add,map_smul,map_smul,hp,hq],add_comm]
    simp only [smul_smul]
    congr 2 <;> field_simp
  have he := orbit J x hx
  simp only [x,zero_mul,cos_zero,sin_zero,one_smul,zero_div,zero_smul,add_zero,one_mul] at he
  have e : 1+(n/√Z)^2=(Z+n^2)/Z := by rw [div_pow,sq_sqrt hZ.le];field_simp
  change √(Z+n^2) • NormedSpace.exp ℝ J p = _
  rw [he,smul_add,smul_smul,smul_smul]
  have h1 : √(Z+n^2)*cos a=√Z := by
    rw [show a=arctan (n/√Z) by rfl,cos_arctan,e,sqrt_div (by positivity)]
    field_simp
  have h2 : √(Z+n^2)*(sin a/n)=1 := by
    rw [show a=arctan (n/√Z) by rfl,sin_arctan,e,sqrt_div (by positivity)]
    field_simp
  rw [h1,h2,one_smul]

end UV.Elastic

namespace UV.Elastic
open Real
open scoped ComplexInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Multiplication by the electric coupling and √(2r) converts the
measured two-body row f(s)=u(s)/√(2ws) into the same q used in the rotation. -/
theorem pair_row {r w s : ℝ} (hr : 0<r) (hw : 0<w) (hs : 0<s) (e : ℝ) (u : H) :
    (e*√(2*r)) • ((√(2*w*s))⁻¹ • u) = (e*√(r/(w*s))) • u := by
  rw [smul_smul,mul_assoc,show 2*w*s=2*(w*s) by ring,
    sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_div hr.le]
  congr 1
  field_simp

/-- T is the reference heat transfer at time τ on this momentum fiber.
Only the free one-photon action and symmetry of T are needed.
In particular no eigenstate property is assumed on the pair f. -/
theorem optical (J : H →L[ℝ] H) (T : H →L[ℂ] H)
    (p f : H) (unit : ‖p‖=1) (orth : ⟪p,f⟫=0)
    {Z r : ℝ} (hZ : 0<Z) (hr : 0<r) (τ e : ℝ)
    (symm : ∀ a b, ⟪a,T b⟫=⟪T a,b⟫) (free : T p = exp (-(r*τ)) • p)
    (hp : let q := (e*√(2*r)) • f; J p = (angle Z ‖q‖ / ‖q‖) • q)
    (hq : let q := (e*√(2*r)) • f; J q = (-(angle Z ‖q‖ * ‖q‖)) • p) :
    let q := (e*√(2*r)) • f
    let d := Z+‖q‖^2
    let x := √(d/(2*r)) • p
    let U := NormedSpace.exp ℝ J
    ⟪U x,T (U x)⟫ = (↑(Z*exp (-(r*τ))/(2*r)) : ℂ) + (e:ℂ)^2*⟪f,T f⟫ := by
  intro q d x U
  have hd : 0<d := by unfold d;positivity
  have h : U x = (√Z/√(2*r)) • p + e • f := by
    have z := rotation J hZ p q hp hq
    change √d • U p = √Z • p + q at z
    unfold x
    rw [map_smul,sqrt_div hd.le,div_eq_mul_inv,mul_comm,mul_smul,z,smul_add,smul_smul]
    unfold q
    rw [smul_smul,inv_mul_eq_div,inv_mul_eq_div,mul_div_cancel_right₀ _ (by positivity)]
  have a : ⟪p,T f⟫=0 := by rw [symm,free,←Complex.coe_smul,inner_smul_left,orth,mul_zero]
  have b : ⟪f,T p⟫=0 := by rw [←inner_conj_symm,←symm,a,map_zero]
  rw [h]
  simp only [←Complex.coe_smul,map_add,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,a,b,mul_zero,add_zero,zero_add]
  rw [free,←Complex.coe_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,unit]
  have sq : ((↑(√Z/√(2*r)) : ℂ))^2 = ↑(Z/(2*r)) := by
    rw [←Complex.ofReal_pow,div_pow,sq_sqrt hZ.le,sq_sqrt (by positivity)]
  rw [←mul_assoc,←pow_two,sq]
  push_cast
  ring
end UV.Elastic

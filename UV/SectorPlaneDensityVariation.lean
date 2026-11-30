import UV.SectorPlaneSourceDensity
import Mathlib.Tactic.NoncommRing

/-! Half-density conjugation and the inverse response on the same copy.
The algebraic identities also apply to endomorphisms of a common invariant
domain on which the product derivatives exist. -/
noncomputable section
namespace UV.SectorPlane
open Real Filter
open scoped Topology

/-- Both logarithmic derivatives come from the given positive source
density and its reciprocal square root. -/
theorem half_density_connection {r : ℝ → ℝ} {t v : ℝ} (hr : 0<r t) (dr : HasDerivAt r v t) :
    let A := (deriv (fun y => log (r y)) t)/2
    HasDerivAt (fun y => √(r y)) (√(r t)*A) t ∧
      HasDerivAt (fun y => (√(r y))⁻¹) (-A*(√(r t))⁻¹) t := by
  intro A
  have pos := sqrt_pos.mpr hr
  have e : A=v/(2*r t) := by
    change deriv (log ∘ r) t/2=_
    rw [((Real.hasDerivAt_log hr.ne').comp t dr).deriv]; ring
  have dh : HasDerivAt (fun y => √(r y)) (√(r t)*A) t := by
    convert (Real.hasDerivAt_sqrt hr.ne').comp t dr using 1
    rw [e]
    field_simp [pos.ne',hr.ne']
    rw [sq_sqrt hr.le,mul_comm]
  refine ⟨dh,?_⟩
  convert dh.inv pos.ne' using 1
  field_simp [pos.ne']

/-- A varying kernel is read relative to the reference density. Its two
endpoint logarithmic slopes then contribute with the same sign. -/
theorem half_density_kernel_derivative {r s : ℝ → ℝ} {K : ℝ → ℂ} {t v z : ℝ} {k : ℂ}
    (hr : 0<r t) (hs : 0<s t) (dr : HasDerivAt r v t) (ds : HasDerivAt s z t) (dk : HasDerivAt K k t) :
    let A := deriv (fun y => log (r y)) t/2
    let B := deriv (fun y => log (s y)) t/2
    HasDerivAt (fun y => (√(r y):ℂ)*K y*(√(s y):ℂ))
      ((√(r t):ℂ)*(k+((A:ℂ)+(B:ℂ))*K t)*(√(s t):ℂ)) t := by
  intro A B
  have h := (((half_density_connection hr dr).1.ofReal_comp).fun_mul dk).fun_mul
    ((half_density_connection hs ds).1.ofReal_comp)
  convert h using 1
  change (√(r t):ℂ)*(k+((A:ℂ)+(B:ℂ))*K t)*(√(s t):ℂ)=
    (((√(r t)*A:ℝ):ℂ)*K t+(√(r t):ℂ)*k)*(√(s t):ℂ)+(√(r t):ℂ)*K t*((√(s t)*B:ℝ):ℂ)
  push_cast
  ring

section Algebra
variable {R : Type*} [Ring R]

def covariantChange (A B dB : R) := dB+(A*B-B*A)

/-- Product rule for inverse endomorphisms on an admissible common domain. -/
theorem inverse_product_change {B C dB dC : R} (leftInv : C*B=1) (prodRule : dB*C+B*dC=0) :
    dC=-(C*dB*C) := by
  have h := congrArg (fun X : R => C*X) prodRule
  change C*(dB*C+B*dC)=C*0 at h
  rw [mul_add,←mul_assoc C B dC,leftInv,one_mul,mul_zero,←mul_assoc] at h
  linear_combination (norm := noncomm_ring) h

theorem covariant_inverse_change {B C dB dC : R} (A : R) (leftInv : C*B=1) (rightInv : B*C=1)
    (prodRule : dB*C+B*dC=0) : covariantChange A C dC= -(C*(covariantChange A B dB)*C) := by
  have l : C*(A*B)*C=C*A := by simp only [mul_assoc,rightInv,mul_one]
  have r : C*(B*A)*C=A*C := by rw [←mul_assoc C B A,leftInv,one_mul]
  simp only [covariantChange,inverse_product_change leftInv prodRule,mul_add,add_mul,mul_sub,sub_mul,l,r]
  noncomm_ring

/-- Product-rule algebra for a differentiable common domain, allowing
unbounded operators on the ambient Hilbert space. W and V are mutually
inverse changes of density there, with dW=W A and dV=−A V. -/
theorem conjugation_product_change (W V A B dB : R) :
    ((W*A)*B+W*dB)*V+(W*B)*(-(A*V))=W*covariantChange A B dB*V := by
  unfold covariantChange
  noncomm_ring

/-- Abstract operator paths on a common invariant domain. Evaluation and
the product derivative suffice, with no boundedness in an ambient norm. -/
theorem common_domain_density_change {P : Type*} [Ring P] (atPoint : P →+* R) (D : P → R)
    (constant : D 1=0) (product : ∀ f g, D (f*g)=D f*atPoint g+atPoint f*D g)
    (W V B C : P) (A : R) (wv : W*V=1) (vw : V*W=1) (bc : B*C=1) (cb : C*B=1)
    (density : D W=atPoint W*A) :
    D (W*B*V)=atPoint W*covariantChange A (atPoint B) (D B)*atPoint V ∧
      covariantChange A (atPoint C) (D C) = -(atPoint C*covariantChange A (atPoint B) (D B)*atPoint C) := by
  have leftW : atPoint V*atPoint W=1 := by rw [←map_mul,vw,map_one]
  have leftB : atPoint C*atPoint B=1 := by rw [←map_mul,cb,map_one]
  have rightB : atPoint B*atPoint C=1 := by rw [←map_mul,bc,map_one]
  have prodW : D W*atPoint V+atPoint W*D V=0 := by rw [←product,wv,constant]
  have prodB : D B*atPoint C+atPoint B*D C=0 := by rw [←product,bc,constant]
  have dv := inverse_product_change leftW prodW
  rw [density,←mul_assoc (atPoint V) (atPoint W) A,leftW,one_mul] at dv
  refine ⟨?_,covariant_inverse_change A leftB rightB prodB⟩
  rw [product,product,map_mul,density,dv,conjugation_product_change]

end Algebra

section Differentiation
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

theorem inverse_curve_change {B C : ℝ → R} {t : ℝ} {dB dC : R} (A : R)
    (hb : HasDerivAt B dB t) (hc : HasDerivAt C dC t)
    (leftInv : C t*B t=1) (rightInv : ∀ᶠ y in 𝓝 t, B y*C y=1) :
    covariantChange A (C t) dC= -(C t*(covariantChange A (B t) dB)*C t) := by
  have eq : (fun y => B y*C y) =ᶠ[𝓝 t] (fun _ => (1:R)) := rightInv
  have h := (hb.fun_mul hc).congr_of_eventuallyEq eq.symm
  exact covariant_inverse_change A leftInv eq.self_of_nhds (h.unique (hasDerivAt_const t 1))

theorem conjugated_curve_change {W V B : ℝ → R} {t : ℝ} {A dV dB : R}
    (hw : HasDerivAt W (W t*A) t) (hv : HasDerivAt V dV t) (hb : HasDerivAt B dB t)
    (leftInv : V t*W t=1) (rightInv : ∀ᶠ y in 𝓝 t, W y*V y=1) :
    HasDerivAt (fun y => W y*B y*V y) (W t*covariantChange A (B t) dB*V t) t := by
  have eq : (fun y => W y*V y) =ᶠ[𝓝 t] (fun _ => (1:R)) := rightInv
  have h := (hw.fun_mul hv).congr_of_eventuallyEq eq.symm
  have dv := inverse_product_change leftInv (h.unique (hasDerivAt_const t 1))
  rw [←mul_assoc (V t) (W t) A,leftInv,one_mul] at dv
  rw [←conjugation_product_change,←dv]
  exact (hw.fun_mul hb).fun_mul hv

end Differentiation
end UV.SectorPlane

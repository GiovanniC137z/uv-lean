import UV.VariationFinishSquare
import UV.VariationFinishSpectral

/-! The transfer commutator. The bounded proof uses Sylvester uniqueness
and an integrated commutator. The spectral-core proof works directly on
the infinitesimal gauge transport of the common spectral representation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.VariationFinish

section Bounded
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem brst_derivative {A L : ℝ → E} {U c : E} {x M a : ℝ}
    (ha : HasDerivAt A U x) (hl : HasDerivAt L (L x*c-c*L x) x)
    (hs : ∀ᶠ t in 𝓝 x, A t * A t = L t + M^2 • (1:E))
    (hp : 0 < a) (hg : Gap (A x) a) (r : ℝ) :
    let P := fun t => heat (A t-M • (1:E)) r
    HasDerivAt P (P x*c-c*P x) x := by
  have h1 := square ha hl hs
  have h2 : A x*(A x*c-c*A x)+(A x*c-c*A x)*A x = L x*c-c*L x := by
    calc
      _ = (A x*A x)*c-c*(A x*A x) := by noncomm_ring
      _ = _ := by
        rw [hs.self_of_nhds,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
        abel
  have h3 := (sylvester hp hg h1).2.1.trans (sylvester hp hg h2).2.1.symm
  let B := A x - M • (1:E)
  have h4 : U = B*c-c*B := by
    unfold B
    rw [h3,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    abel
  have h := duhamel (ha.sub_const (M • (1:E))) r
  rw [h4,← intertwine B B c r,neg_sub] at h
  exact h

end Bounded

/-- Multiplication on an invariant operator core obeys the Leibniz rule.
Elements can be operator-valued germs restricted to the core. -/
structure CoreVariation (R : Type*) [Ring R] where
  d : R →+ R
  product : ∀ A B, d (A*B) = d A * B + A * d B

theorem square_on_core {R : Type*} [Ring R] (u v : CoreVariation R)
    (A L Z : R) (hs : A*A = L+Z) (hz : v.d Z = 0) :
    A * v.d A + v.d A * A = v.d L ∧
    A * u.d (v.d A) + u.d (v.d A) * A =
      u.d (v.d L) - u.d A * v.d A - v.d A * u.d A := by
  have he := congrArg v.d hs
  rw [v.product,map_add,hz,add_zero] at he
  refine ⟨(add_comm ..).trans he,?_⟩
  have hd := congrArg u.d he
  rw [map_add,u.product,u.product] at hd
  rw [← hd]
  abel

section Core

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]

/-- Gauge transport on first-order pairs (value, variation). A is even,
so no extra sign enters the derivative of its action on a field. -/
def lift (A B : Module.End ℂ V) (x : V × V) := (A x.1,B x.1+A x.2)

def forward (F : V ≃ₗ[ℂ] H) (c : Module.End ℂ V) (x : V × V) :=
  (F x.1,F (x.2+c x.1))

def backward (F : V ≃ₗ[ℂ] H) (c : Module.End ℂ V) (u : H × H) :=
  (F.symm u.1,F.symm u.2-c (F.symm u.1))

theorem transport_inverse (F : V ≃ₗ[ℂ] H) (c : Module.End ℂ V) :
    Function.LeftInverse (backward F c) (forward F c) ∧
    Function.RightInverse (backward F c) (forward F c) := by
  constructor <;> intro x <;> simp [forward,backward]

def pulled (F : V ≃ₗ[ℂ] H) (D : Module.End ℂ H) : Module.End ℂ V :=
  F.symm.toLinearMap.comp (D.comp F.toLinearMap)

def transported (F : V ≃ₗ[ℂ] H) (c : Module.End ℂ V) (D : Module.End ℂ H)
    (x : V × V) := backward F c (lift D 0 (forward F c x))

theorem transported_action (F : V ≃ₗ[ℂ] H) (c : Module.End ℂ V) (D : Module.End ℂ H)
    (x : V × V) :
    transported F c D x =
      lift (pulled F D) (pulled F D*c-c*pulled F D) x := by
  simp [transported,forward,backward,lift,pulled,Module.End.mul_apply]
  abel

/-- In spectral coordinates D acts by multiplication by the spectral
value and T by the transfer function evaluated at that same value.
The calculation works for any multiplicity, including nondiscrete
spectra. The two multiplication operators do not vary in the transported
frame. The first line checks that this frame implements the stipulated
variation of L. The next two give the full-field identities. -/
theorem core_brst (F : V ≃ₗ[ℂ] H) (c : Module.End ℂ V) (D T : Module.End ℂ H)
    {L dL : Module.End ℂ V} (hl : L = pulled F D) (hd : dL = L*c-c*L)
    (χ : V) :
    let P := pulled F T
    (∀ x, transported F c D x = lift L dL x) ∧
    (∀ x, (transported F c T (x,0)).2 = (P*c-c*P) x) ∧
    (transported F c T (χ,-c χ)).2 = -c (P χ) := by
  intro P
  refine ⟨fun x => by rw [hd,hl,transported_action],fun x => ?_,?_⟩
  · simp [transported_action,lift,P]
  · simp [transported_action,lift,P,Module.End.mul_apply]
    abel

end Core
end UV.VariationFinish

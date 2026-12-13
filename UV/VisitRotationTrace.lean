import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Algebraic finite-rank traces on the common invariant domain. -/
noncomputable section
namespace UV.VisitRotation
open Module
variable {E : Type} [AddCommGroup E] [Module ℂ E]

def Tr (A : End ℂ E) (z : ℂ) : Prop :=
  ∀ (ι : Type) (b : Basis ι ℂ E), HasSum (fun i => b.repr (A (b i)) i) z

theorem Tr.add {A B : End ℂ E} {z w : ℂ} (a : Tr A z) (b : Tr B w) :
    Tr (A+B) (z+w) := by
  intro ι e
  simpa using (a ι e).add (b ι e)

theorem Tr.sub {A B : End ℂ E} {z w : ℂ} (a : Tr A z) (b : Tr B w) :
    Tr (A-B) (z-w) := by
  intro ι e
  simpa using (a ι e).sub (b ι e)

theorem Tr.scale {A : End ℂ E} {z : ℂ} (a : Tr A z) (c : ℂ) :
    Tr (c • A) (c*z) := by
  intro ι e
  simpa using (a ι e).mul_left c

theorem Tr.unique {A : End ℂ E} {z w : ℂ} (a : Tr A z) (b : Tr A w) : z=w :=
  (a _ (Module.Free.chooseBasis ℂ E)).unique (b _ _)

def dyad (x : E) (f : E →ₗ[ℂ] ℂ) : End ℂ E := f.smulRight x

theorem dyad_trace (x : E) (f : E →ₗ[ℂ] ℂ) : Tr (dyad x f) (f x) := by
  intro ι b
  have h := congrArg f (b.linearCombination_repr x)
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum] at h
  have hsum : HasSum (fun i => b.repr (dyad x f (b i)) i) (∑ i ∈ (b.repr x).support, b.repr (dyad x f (b i)) i) := hasSum_sum_of_ne_finset_zero (s:=(b.repr x).support) (f:=fun i => b.repr (dyad x f (b i)) i) (by
    intro i hi
    simp [dyad,Finsupp.notMem_support_iff.mp hi])
  convert hsum using 1
  simpa [dyad,mul_comm] using h.symm

inductive FiniteDyads : End ℂ E → Prop
  | one (x : E) (f : E →ₗ[ℂ] ℂ) : FiniteDyads (dyad x f)
  | add {A B} : FiniteDyads A → FiniteDyads B → FiniteDyads (A+B)

theorem cycle {A : End ℂ E} (h : FiniteDyads A) (B : End ℂ E) :
    ∃ z, Tr (A*B) z ∧ Tr (B*A) z := by
  induction h with
  | one x f =>
    refine ⟨f (B x),dyad_trace x (f.comp B),?_⟩
    rw [show B*dyad x f = dyad (B x) f by ext y; simp [dyad]]
    exact dyad_trace _ _
  | add _ _ ha hb =>
    obtain ⟨z,a,b⟩ := ha
    obtain ⟨w,c,d⟩ := hb
    rw [add_mul,mul_add]
    exact ⟨_,a.add c,b.add d⟩

theorem conjugate (T U R : End ℂ E) (hu : U*R=1) (hf : FiniteDyads (U-1)) :
    Tr (R*T*U-T) 0 := by
  obtain ⟨z,a,b⟩ := cycle hf (R*T)
  have eq : R*T*(U-1)-(U-1)*(R*T) = R*T*U-T := by
    rw [mul_sub,sub_mul,←mul_assoc U,hu,one_mul,one_mul,mul_one]
    abel
  simpa only [eq,sub_self] using b.sub a

theorem rotation_traces (T U R V : End ℂ E) (hu : U*R=1)
    (hf : FiniteDyads (U-1)) (hv : V=R*T*U-T) (hV : FiniteDyads V) :
    Tr V 0 ∧ ∃ z w, Tr (T*V) z ∧ Tr (V^2) w ∧ 2*z+w=0 := by
  refine ⟨hv.symm ▸ conjugate T U R hu hf,?_⟩
  obtain ⟨z,a,b⟩ := cycle hV T
  have e : R*T^2*U-T^2-(V*T+T*V) = V^2 := by
    rw [hv]
    have q : R*T*U*(R*T*U)=R*T^2*U := by simp only [pow_two,mul_assoc]; rw [←mul_assoc U R,hu,one_mul]
    calc
      _ = (R*T*U-T)^2 + (R*T^2*U - R*T*U*(R*T*U)) := by noncomm_ring
      _ = _ := by rw [q,sub_self,add_zero]
  have l := (conjugate (T^2) U R hu hf).sub (a.add b)
  rw [e] at l
  exact ⟨z,_,b,l,by ring⟩

/-- p is the photon basis vector, u the massive row and v its image
under the square root of the perturbed mass. P, F, G are their bras. -/
def block (p u v : E) (P F G : E →ₗ[ℂ] ℂ) (g M : ℂ) : End ℂ E :=
  dyad p ((g^2*M) • P + g • G) + dyad v (g • P) - dyad u (g^2 • F)

theorem block_product (p u v : E) (P F G : E →ₗ[ℂ] ℂ) (g M : ℂ) (A : End ℂ E) :
    Tr (A * block p u v P F G g M)
      ((g^2*M*P (A p)+g*G (A p))+g*P (A v)-g^2*F (A u)) := by
  have d (y : E) (l : E →ₗ[ℂ] ℂ) : Tr (A * dyad y l) (l (A y)) := by
    rw [show A*dyad y l = dyad (A y) l by ext z; simp [dyad]]
    exact dyad_trace _ _
  rw [block,mul_sub,mul_add]
  exact ((d _ _).add (d _ _)).sub (d _ _)

theorem block_traces (p u v : E) (P F G : E →ₗ[ℂ] ℂ) (g : ℂ) (T : End ℂ E)
    (hp : P p=1) (pu : P u=0) (pv : P v=0) (fp : F p=0) (gp : G p=0)
    (tp : T p=0) (pt : P (T v)=0)
    (root : G v = F (T u)-g^2*(F u)^2) :
    let V := block p u v P F G g (F u)
    Tr V 0 ∧ Tr (V^2) (2*g^2*F (T u)) ∧ Tr (T*V) (-(g^2*F (T u))) := by
  intro V
  have h := block_product p u v P F G g (F u)
  refine ⟨?_,?_,?_⟩
  · simpa [V,hp,gp,pv] using h 1
  · rw [pow_two]
    have he := h V
    have eq : g^2*F u*P (V p)+g*G (V p)+g*P (V v)-g^2*F (V u) = 2*g^2*F (T u) := by
      simp [V,block,dyad,hp,pu,pv,fp,gp,root]
      ring
    rw [eq] at he
    exact he
  · simpa [tp,pt,V] using h T

theorem insertions {A : End ℂ E} (h : FiniteDyads A) (B : End ℂ E) :
    FiniteDyads (B*A) ∧ FiniteDyads (A*B) := by
  induction h with
  | one x f =>
    rw [show B*dyad x f = dyad (B x) f by ext z; simp [dyad]]
    exact ⟨.one _ _,.one x (f.comp B)⟩
  | add _ _ ha hb =>
    rw [mul_add,add_mul]
    exact ⟨.add ha.1 hb.1,.add ha.2 hb.2⟩

theorem fixed_null_traces (T U R : End ℂ E) (hu : U*R=1)
    (hf : FiniteDyads (U-1)) :
    let V := R*T*U-T
    Tr V 0 ∧ ∃ z w, Tr (T*V) z ∧ Tr (V^2) w ∧ 2*z+w=0 := by
  apply rotation_traces T U R _ hu hf rfl
  have eq : R*T*U-T = R*T*(U-1)+(U-1)*(-(R*T)) := by
    rw [mul_neg,mul_sub,sub_mul,←mul_assoc U,hu,one_mul,one_mul,mul_one]
    abel
  rw [eq]
  exact .add (insertions hf _).1 (insertions hf _).2

theorem square_root_traces (p u : E) (P F : E →ₗ[ℂ] ℂ) (g : ℂ) (T S : End ℂ E)
    (hp : P p=1) (pu : P u=0) (fp : F p=0)
    (tp : T p=0) (pt : ∀ y, P (T y)=0)
    (sp : S p=0) (ps : ∀ y, P (S y)=0)
    (root : S^2 = T - g^2 • dyad u F) :
    let V := block p u (S u) P F (F.comp S) g (F u)
    Tr V 0 ∧ Tr (V^2) (2*g^2*F (T u)) ∧ Tr (T*V) (-(g^2*F (T u))) := by
  apply block_traces _ _ _ _ _ _ _ _ hp pu (ps _) fp (by simp [sp]) tp (pt _)
  change F ((S^2) u) = _
  rw [root]
  simp only [dyad,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,map_sub,map_smul,smul_eq_mul]
  ring
end UV.VisitRotation

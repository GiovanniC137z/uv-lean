import UV.NextFWBranch
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Termwise adjunction of the two signed ordered exponentials on
their admitted domain. The generator is applied only to vectors in its
domain. No boundedness or differentiability in carrier time is needed. -/
noncomputable section
namespace UV.SectorPlane.Dyson
open MeasureTheory Set
open scoped ComplexInnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (Y : ℝ → H → H) (D : ℝ → Set H)

/-- Increasing time acts first from the right. -/
def up (ts : List ℝ) (f:H) := ts.foldl (fun x t=>Y t x) f
def down (ts : List ℝ) (i:H) := ts.foldr Y i

def onDomain : List ℝ → H → H → Prop
  | [],_,_ => True
  | t::ts,i,f => f∈D t ∧ down Y ts i∈D t ∧ onDomain ts i (Y t f)

theorem word_adjoint (sym : ∀ t x y, x∈D t → y∈D t → ⟪Y t x,y⟫=⟪x,Y t y⟫)
    (ts : List ℝ) (i f:H) (adm:onDomain Y D ts i f) :
    ⟪f,down Y ts i⟫ = conj ⟪i,up Y ts f⟫ := by
  induction ts generalizing f with
  | nil => exact (inner_conj_symm f i).symm
  | cons t ts ih =>
    change ⟪f,Y t (down Y ts i)⟫=conj ⟪i,up Y ts (Y t f)⟫
    rw [←sym t _ _ adm.1 adm.2.1]
    exact ih _ adm.2.2

/-- Both integrations use the same positive simplex. The integration
orientation occurs once, in the branch-dependent power of i. -/
def chamber (R:ℝ) (n:ℕ) : Measure (Fin n→ℝ) :=
  volume.restrict {t|StrictMono t ∧ ∀ j,t j∈Icc (-R) R}
def plus (i f:H) (R:ℝ) (n:ℕ) :=
  (-Complex.I)^n * ∫ t, ⟪i,up Y (List.ofFn t) f⟫ ∂chamber R n
def minus (i f:H) (R:ℝ) (n:ℕ) :=
  Complex.I^n * ∫ t, ⟪f,down Y (List.ofFn t) i⟫ ∂chamber R n

def Admitted (i f:H) (R:ℝ) (n:ℕ) :=
  (∀ᵐ t ∂chamber R n,onDomain Y D (List.ofFn t) i f) ∧
  Integrable (fun t=>⟪i,up Y (List.ofFn t) f⟫) (chamber R n)

theorem term_adjoint (sym : ∀ t x y, x∈D t → y∈D t → ⟪Y t x,y⟫=⟪x,Y t y⟫)
    (i f:H) (R:ℝ) (n:ℕ) (adm:Admitted Y D i f R n) :
    Integrable (fun t=>⟪f,down Y (List.ofFn t) i⟫) (chamber R n) ∧
      minus Y i f R n = conj (plus Y i f R n) := by
  have a : (fun t=>⟪f,down Y (List.ofFn t) i⟫) =ᵐ[chamber R n]
      (fun t=>conj ⟪i,up Y (List.ofFn t) f⟫) :=
    adm.1.mono fun t h=>word_adjoint Y D sym _ _ _ h
  refine ⟨(Complex.conjCLE.toContinuousLinearMap.integrable_comp adm.2).congr a.symm,?_⟩
  rw [minus,integral_congr_ae a,integral_conj,plus,map_mul,map_pow,map_neg,Complex.conj_I,neg_neg]

/-- For A the ascending ket is f and the descending ket is i. Existence
of the first scalar Dyson sum entails existence of its reversed sum. -/
theorem antiverse_sum (sym : ∀ t x y, x∈D t → y∈D t → ⟪Y t x,y⟫=⟪x,Y t y⟫)
    (i f:H) (R:ℝ) (adm:∀ n,Admitted Y D i f R n) (z:ℂ)
    (hz:HasSum (plus Y i f R) z) :
    HasSum (minus Y i f R) (conj z) := by
  have eq : minus Y i f R = Complex.conjCLE ∘ plus Y i f R :=
    funext fun n => (term_adjoint Y D sym i f R n (adm n)).2
  rw [eq]
  exact hz.map Complex.conjCLE Complex.conjCLE.continuous

end UV.SectorPlane.Dyson

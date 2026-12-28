import UV.ZeroKuboPointwise
import UV.ZeroKuboLocalized

/-! Assemble the three radial matrix estimates under independent gauge corrections on the two varied fields. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def limitTable (R K Q : Table I) : Table I :=
  R*Q*R+((R*K*R)*Q*R+R*Q*(R*K*R))+((R*K*R)*Q*R+R*Q*(R*K*R))

theorem bound_gap {A B C : Mat I} (ha : Skew A) (hb : Skew B) (hc : Skew C)
    {R K Q : Table I} {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (ia : Below (inverseAt A t) R) (ib : Below (inverseAt B t) R)
    (ic : Below (inverseAt C t) R) (hk : ∀ i j,0≤K i j)
    (h₁ : ∀ i j, ‖(B-A) i j‖^2≤K i j*Q i j)
    (h₂ : ∀ i j, ‖(C-A) i j‖^2≤K i j*Q i j)
    (h₃ : Below ((B-A)+(C-A)) Q) :
    Below (gap A B C t) (limitTable R K Q) := by
  have h₄ := (double_budget hk h₃.nonneg h₁ ib).scale ht
  have h₅ := (double_budget hk h₃.nonneg h₂ ic).scale ht
  have hh := (ia.mul (h₃.sub (h₄.add h₅))).mul ia
  rw [gap_expand ha hb hc]
  convert hh using 1
  simp only [limitTable,mul_add,add_mul,Matrix.mul_assoc,add_assoc]

def resolvent (M : Mesh I) (s b K : ℝ) : Table I := 1 + reserve b K • shell M s

theorem below_R (M : Mesh I) {s b K : ℝ} (hK : 0≤K) (hr : Row M 1 K)
    (hb : 0≤b) (hs : 0≤s) (hu : s≤1) (hc : s*b*K≤1/2)
    {A : Mat I} (ha : ∀ i j, ‖A i j‖≤b*shell M 3 i j)
    (h : Skew A) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below (inverseAt A t) (resolvent M s b K) := by
  have hh : Below (inverseAt A t-1) (reserve b K • shell M s) :=
    inverse_bound M hK hr hb hs hu hc ha h ht
  have hi : Below (1 : Mat I) 1 := by
    intro i j
    by_cases h : i=j <;> simp [h,one_apply]
  rw [show inverseAt A t=1+(inverseAt A t-1) by abel]
  exact hi.add hh

theorem phase_budget (M : Mesh I) {s b K : ℝ} (hK : 0≤K) (hr : Row M 1 K)
    (hb : 0≤b) (hs : 0≤s) (hu : s≤1) (hc : s*b*K≤1/2)
    {A : Mat I} (ha : ∀ i j, ‖A i j‖≤b*shell M 3 i j) (h : Skew A)
    {p : I → ℂ} (hp : ∀ i,conj (p i)= -p i)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below (inverseAt (twist p A) t) (resolvent M s b K) := by
  apply below_R M hK hr hb hs hu hc _ (twist_skew p h hp) ht
  have hh (i) : (p i).re=0 := by
    have hv := congrArg Complex.re (hp i)
    rw [Complex.conj_re,Complex.neg_re] at hv
    linarith
  intro i j
  rw [twist_norm,hh,hh,sub_zero,Real.exp_zero,one_mul]
  exact ha i j

end UV.SlabPhoton.FiniteHop

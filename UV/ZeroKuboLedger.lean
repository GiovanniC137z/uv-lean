import UV.ZeroKuboWeighted
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Average a marked matrix between two charged strings. The direction is always measured in the same volume convention as the kinetic form. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I Y : Type} [Fintype I] [MeasurableSpace Y]
   {ν : Measure Y} {M : Mesh I} {a : ℝ} {o : I} {C : ℝ}
   {P R : Table I} {u v : ℝ} {Q : Y → Table I}
def Mirror (S : Table I) := ∀ i j,S j i=S i j

structure Budget (ν : Measure Y) (M : Mesh I) (a : ℝ) (o : I) (C : ℝ)
    (Q : Y → Table I) : Prop where
  pos : 0≤C
  int : ∀ i j, Integrable (fun y => Q y i j) ν
  price : ∀ i j,(∫ y,Q y i j ∂ν)≤C*reach M a o i*reach M a o j

theorem sandwich_expand (P Q R : Table I) (o : I) :
    (P*Q*R) o o=∑ j,∑ i, (P o i*Q i j)*R j o := by
  simp only [Matrix.mul_apply,Finset.sum_mul]

theorem average (hp : Paid M a P u) (hr : Paid M a R v) (hs : Mirror R)
    (h : Budget ν M a o C Q) :
    Integrable (fun y => (P*Q y*R) o o) ν ∧
    (∫ y,(P*Q y*R) o o ∂ν)≤u*v*C*M.r o^2 := by
  have hi (j i : I) : Integrable (fun y => (P o i*Q y i j)*R j o) ν :=
    ((h.int i j).const_mul _).mul_const _
  have hj (j : I) : Integrable (fun y => ∑ i,(P o i*Q y i j)*R j o) ν :=
    integrable_finset_sum _ fun i _ => hi j i
  simp only [sandwich_expand]
  refine ⟨integrable_finset_sum _ fun j _ => hj j,?_⟩
  rw [integral_finset_sum _ (fun j _ => hj j)]
  have hc : 0≤C := h.pos
  have hr0 : 0≤∑ i,R o i*reach M a o i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hr.nn o i) (mul_nonneg (Real.exp_pos _).le (M.r0 _))
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul (hp.pay o) (hr.pay o) hr0 (mul_nonneg hp.pos (M.r0 _))) hc
  apply le_trans _ (hprod.trans_eq (by ring))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finset_sum _ (fun i _ => hi j i),Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_mul_const,integral_const_mul,hs o j]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.price i j) (hp.nn o i)) (hr.nn o j)).trans_eq
  ring

def bill (u v : ℝ) := u*u+(v*u+u*v)+(v*u+u*v)

theorem integrated_bound {K : Table I} (hp : Paid M a P u) (hs : Mirror P)
    (hr : Paid M a (P*K*P) v) (hs' : Mirror (P*K*P))
    (h : Budget ν M a o C Q) :
    Integrable (fun y => limitTable P K (Q y) o o) ν ∧
    (∫ y,limitTable P K (Q y) o o ∂ν)≤bill u v*C*M.r o^2 := by
  obtain ⟨h₁,b₁⟩ := average hp hp hs h
  obtain ⟨h₂,b₂⟩ := average hr hp hs h
  obtain ⟨h₃,b₃⟩ := average hp hr hs' h
  simp only [limitTable,Matrix.add_apply]
  refine ⟨(h₁.add (h₂.add h₃)).add (h₂.add h₃),?_⟩
  have hi : Integrable (fun y => (P*K*P*Q y*P) o o + (P*Q y*(P*K*P)) o o) ν := h₂.add h₃
  have hj : Integrable (fun y => (P*Q y*P) o o + ((P*K*P*Q y*P) o o + (P*Q y*(P*K*P)) o o)) ν := h₁.add hi
  rw [integral_add hj hi,integral_add h₁ hi,
    integral_add h₂ h₃]
  unfold bill
  linarith

end UV.SlabPhoton.FiniteHop

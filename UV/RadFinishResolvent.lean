import UV.ThermalCompactSpectrumGibbs
import UV.RevisionPairThreshold
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Compact form realization for the zero-charge pair Hamiltonian

Use the free, positively shifted form norm in V. Its embedding into
the physical Hilbert space H is J. A bounded symmetric perturbation A in
these coordinates gives the resolvent J(1+A)⁻¹J†. No interacting eigenbasis
or lower energy estimate is supplied.
-/

noncomputable section
open Set Filter ContinuousLinearMap
open scoped ComplexInnerProductSpace ComplexConjugate Topology
namespace UV.RadFinish

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Form (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  J : V →L[ℂ] H
  dense : DenseRange J
  injective : Function.Injective J
  compact : IsCompactOperator J
  A : V →L[ℂ] V
  small : ‖A‖ < 1
  symm : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫

omit [CompleteSpace V] in
theorem self_re (x : V) : (⟪x,x⟫).re = ‖x‖^2 :=
  (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm

namespace Form
variable (F : Form V H)
def B : V →L[ℂ] V := 1 + F.A

def energy (x : V) : ℝ := (⟪x,F.B x⟫).re

omit [CompleteSpace V] [CompleteSpace H] in
theorem symmetric (x y : V) : ⟪F.B x,y⟫ = ⟪x,F.B y⟫ := by
  change ⟪x + F.A x,y⟫ = ⟪x,y + F.A y⟫
  rw [inner_add_left, inner_add_right, F.symm]

omit [CompleteSpace V] [CompleteSpace H] in
theorem coercive (x : V) : (1 - ‖F.A‖) * ‖x‖^2 ≤ F.energy x := by
  have h := ((Complex.abs_re_le_norm ⟪x,F.A x⟫).trans
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (F.A.le_opNorm x) (norm_nonneg x))))
  change _ ≤ (⟪x, x + F.A x⟫).re
  rw [inner_add_right, Complex.add_re, self_re]
  linarith [(abs_le.mp h).1]

omit [CompleteSpace V] [CompleteSpace H] in
theorem nonneg (x : V) : 0 ≤ F.energy x :=
  (mul_nonneg (sub_nonneg.mpr F.small.le) (sq_nonneg _)).trans (F.coercive x)

def unit : (V →L[ℂ] V)ˣ := Units.oneSub (-F.A) (by simpa using F.small)

omit [CompleteSpace H] in
theorem unit_eq : (F.unit : V →L[ℂ] V) = F.B := by
  change 1 - -F.A = 1 + F.A
  rw [sub_neg_eq_add]

def solve : H →L[ℂ] V := (↑F.unit⁻¹ : V →L[ℂ] V).comp F.J.adjoint
def R : H →L[ℂ] H := F.J.comp F.solve

theorem solve_eq (x : H) : F.B (F.solve x) = F.J.adjoint x := by
  change (F.B * (↑F.unit⁻¹ : V →L[ℂ] V)) (F.J.adjoint x) = _
  rw [← F.unit_eq, Units.mul_inv]
  rfl

theorem weak (u : V) (x : H) : ⟪u,F.B (F.solve x)⟫ = ⟪F.J u,x⟫ := by
  rw [F.solve_eq, adjoint_inner_right]

theorem R_symmetric (x y : H) : ⟪F.R x,y⟫ = ⟪x,F.R y⟫ := by
  change ⟪F.J (F.solve x), y⟫ = ⟪x,F.J (F.solve y)⟫
  rw [← F.weak, ← F.symmetric, F.solve_eq, adjoint_inner_left]

theorem R_positive (x : H) : (⟪x,F.R x⟫).re = F.energy (F.solve x) := by
  rw [energy, F.weak, ← inner_conj_symm, Complex.conj_re]
  rfl

theorem R_injective : Function.Injective F.R := by
  intro x y he
  have h : F.solve x = F.solve y := F.injective he
  have hu := F.dense.equalizer (g := fun z => ⟪z,x⟫) (h := fun z => ⟪z,y⟫)
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) (by
      funext z
      simp only [Function.comp_apply, ← F.weak, h])
  exact ext_inner_left ℂ fun z => congrFun hu z

theorem R_compact : IsCompactOperator F.R := F.compact.comp_clm F.solve

theorem R_selfAdjoint : IsSelfAdjoint F.R :=
  isSelfAdjoint_iff_isSymmetric.mpr F.R_symmetric

theorem diagonal :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ),
      ∀ i, 0 < e i ∧ F.R (b i) = (e i : ℂ) • b i := by
  obtain ⟨ι,c,b,e,h,_⟩ := ThermalPair.compact_resolvent_hamiltonian_basis F.R F.R_injective
    F.R_compact F.R_selfAdjoint (fun x => by rw [F.R_positive]; exact F.nonneg _) 0
  exact ⟨ι,c,b,e,h⟩

theorem eigen_lift {x : H} {zval : ℝ} (hz : 0 < zval) (he : F.R x = (zval : ℂ) • x) :
    ∃ u : V, F.J u = x ∧ ∀ z : V, ⟪z,F.B u⟫ = (zval⁻¹ : ℝ) * ⟪F.J z,x⟫ := by
  refine ⟨((zval⁻¹ : ℝ) : ℂ) • F.solve x, ?_, ?_⟩
  · rw [map_smul]
    change ((zval⁻¹ : ℝ) : ℂ) • F.R x = x
    rw [he, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hz.ne', Complex.ofReal_one, one_smul]
  · intro z
    rw [map_smul, inner_smul_right, F.weak]

theorem eigen_energy {x : H} {zval : ℝ} (hz : 0 < zval) (he : F.R x = (zval : ℂ) • x) :
    ∃ u : V, F.J u = x ∧ F.energy u = zval⁻¹ * ‖x‖^2 := by
  obtain ⟨u,hu,h⟩ := F.eigen_lift hz he
  refine ⟨u,hu,?_⟩
  rw [energy, h, hu, Complex.re_ofReal_mul, self_re]

theorem bound_of_basis {ι : Type} (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
    (h : ∀ i, F.R (b i) = (e i : ℂ) • b i)
    {M : ℝ} (hM : ∀ i, e i ≤ M) (x : H) : (⟪x,F.R x⟫).re ≤ M*‖x‖^2 := by
  have hs := Complex.hasSum_re (b.hasSum_inner_mul_inner x (F.R x))
  have ht := (Complex.hasSum_re (b.hasSum_inner_mul_inner x x)).mul_left M
  rw [self_re] at ht
  apply hasSum_le _ hs ht
  intro i
  rw [← F.R_symmetric, h, inner_smul_left, Complex.conj_ofReal, mul_left_comm,
    Complex.re_ofReal_mul, ← inner_conj_symm (b i) x, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
  exact mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)

theorem transfer (M : ℝ) (hp : 0 < M)
    (h : ∀ x, (⟪x,F.R x⟫).re ≤ M*‖x‖^2) (u : V) :
    M⁻¹ * ‖F.J u‖^2 ≤ F.energy u := by
  let w := ((M⁻¹ : ℝ) : ℂ) • F.solve (F.J u)
  have hw : F.energy w = M⁻¹ * (M⁻¹ * F.energy (F.solve (F.J u))) := by
    unfold energy w
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h₁ : (⟪u,F.B w⟫).re = M⁻¹ * ‖F.J u‖^2 := by
    unfold w
    rw [map_smul, inner_smul_right, F.weak, Complex.re_ofReal_mul, self_re]
  have h₂ : (⟪w,F.B u⟫).re = M⁻¹ * ‖F.J u‖^2 := by
    rw [← F.symmetric, ← inner_conj_symm, Complex.conj_re, h₁]
  have hs : F.energy w ≤ M⁻¹ * ‖F.J u‖^2 := by
    rw [hw, ← F.R_positive]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (inv_mul_le_iff₀ hp).mpr (h _)
  have nh := F.nonneg (u-w)
  rw [energy,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    Complex.sub_re,Complex.sub_re,Complex.sub_re, h₁, h₂] at nh
  unfold energy at *
  linarith

theorem ground (hne : ∃ u, F.J u ≠ 0) :
    ∃ (E : ℝ) (u : V), ‖F.J u‖ = 1 ∧ F.energy u = E ∧
      (∀ v, E * ‖F.J v‖^2 ≤ F.energy v) ∧
      ∀ z : V, ⟪z,F.B u⟫ = (E : ℂ) * ⟪F.J z,F.J u⟫ := by
  classical
  obtain ⟨ι,_,b,e,h⟩ := F.diagonal
  have hi : Nonempty ι := by
    by_contra! he
    obtain ⟨u,hu⟩ := hne
    have ht := (b.hasSum_repr (F.J u)).tsum_eq
    simp at ht
    exact hu ht.symm
  obtain ⟨i⟩ := hi
  have hfin := ThermalPair.compact_eigenvalue_cutoff_finite F.R F.R_compact b e (fun j => (h j).2)
    (h i).1
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image hfin.toFinset e
    ⟨i, hfin.mem_toFinset.mpr (le_refl (e i))⟩
  have htop (l : ι) : e l ≤ e j := by
    rcases le_total (e i) (e l) with hl | hl
    · exact hmax l (hfin.mem_toFinset.mpr hl)
    · exact hl.trans (hfin.mem_toFinset.mp hj)
  obtain ⟨u,hu,he⟩ := F.eigen_lift (h j).1 (h j).2
  refine ⟨(e j)⁻¹,u,by rw [hu,b.orthonormal.norm_eq_one],?_, F.transfer _ (h j).1
    (F.bound_of_basis b e (fun i => (h i).2) htop), ?_⟩
  · rw [energy,he,hu,Complex.re_ofReal_mul,self_re,b.orthonormal.norm_eq_one,one_pow,mul_one]
  · rw [hu]
    exact he
end Form
end UV.RadFinish

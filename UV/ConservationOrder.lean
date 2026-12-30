import UV.ConservationOptical
import Mathlib.Data.Finsupp.Antidiagonal

/-! Coefficient unitarity for arbitrary multidegrees. The convolution includes the zeroth coefficient and both interference terms. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable {M : Type*} [AddCommMonoid M] [DecidableEq M] [Finset.HasAntidiagonal M]

theorem select_left (α : M) (f : M → ℝ) :
    ∑ p ∈ Finset.antidiagonal α, (if p.1=0 then f p.2 else 0) = f α := by
  rw [Finset.sum_eq_single (0,α)]
  · simp
  · rintro ⟨b,c⟩ h hne
    have hh : b+c=α := Finset.mem_antidiagonal.mp h
    by_cases hb : b=0
    · subst b
      simp at hh
      exact False.elim (hne (by rw [hh]))
    simp [hb]
  simp [Finset.mem_antidiagonal]

theorem select_right (α : M) (f : M → ℝ) :
    ∑ p ∈ Finset.antidiagonal α, (if p.2=0 then f p.1 else 0) = f α := by
  rw [Finset.sum_eq_single (α,0)]
  · simp
  · rintro ⟨b,c⟩ h hne
    have hh : b+c=α := Finset.mem_antidiagonal.mp h
    by_cases hc : c=0
    · subst c
      simp at hh
      exact False.elim (hne (by rw [hh]))
    simp [hc]
  simp [Finset.mem_antidiagonal]

def outgoing (v : F) (a : M → F) (β : M) := (if β=0 then v else 0) + Complex.I • a β

omit [CompleteSpace F] [Finset.HasAntidiagonal M] in
theorem outgoing_cross (v : F) (a : M → F) (β γ : M) :
    (inner ℂ (outgoing v a β) (outgoing v a γ)).re =
    (if β=0 then (if γ=0 then ‖v‖^2 else 0) else 0) -
    (if β=0 then (inner ℂ v (a γ)).im else 0) -
    (if γ=0 then (inner ℂ v (a β)).im else 0) +
      (inner ℂ (a β) (a γ)).re := by
  have h (x : F) : (inner ℂ x v).im = -(inner ℂ v x).im := by
    rw [←inner_conj_symm]
    rfl
  have e : (inner ℂ v v).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  by_cases hb : β=0 <;> by_cases hg : γ=0 <;>
    simp [outgoing,hb,hg,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      Complex.mul_re,Complex.mul_im,e,h] <;> ring

omit [CompleteSpace F] in
theorem coefficient_forward (v : F) (a : M → F) (α : M)
    (h : ∑ p ∈ Finset.antidiagonal α, inner ℂ (outgoing v a p.1) (outgoing v a p.2) =
      if α=0 then (↑(‖v‖^2) : ℂ) else 0) :
    2*(inner ℂ v (a α)).im =
      ∑ p ∈ Finset.antidiagonal α, (inner ℂ (a p.1) (a p.2)).re := by
  have g := congrArg Complex.re h
  simp only [Complex.re_sum,outgoing_cross,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    apply_ite Complex.re,Complex.ofReal_re,Complex.zero_re] at g
  rw [select_left α (fun γ => if γ=0 then ‖v‖^2 else 0),
    select_left α (fun γ => (inner ℂ v (a γ)).im),
    select_right α (fun β => (inner ℂ v (a β)).im)] at g
  linarith

end UV.SectorPlane

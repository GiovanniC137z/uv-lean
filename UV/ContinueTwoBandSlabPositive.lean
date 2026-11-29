import UV.ContinueTwoBandSlabRealVacuum
import UV.ContinueTwoBandSlabRelativeDeterminant
import UV.ContinueTwoBandFourierPolygon

/-! The finite-slab unexpanded determinant is strictly positive at real
periodic gauge backgrounds in the convergent hopping regime. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace UV.SectorPlane

theorem twoBand_slab_closed_cycle_real (T : ℝ)
    {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x)) (n : ℕ) :
    let C := twoBandSlabClosedCycle T hA hφ hm q g hσ h₁ h₂ h₃ n
    C = conj C := by
  dsimp only
  rw [twoBand_slab_closed_polygon]
  have he (i : Fin (2*n+2)) : (if i.val%2=0 then false else true) = !(decide (i.val%2=0)) := by
    split_ifs with h <;> simp [h]
  simp only [he,finRotate_succ_apply]
  exact twoBand_slab_polygon_real n T A φ m q g σ L₁ L₂ L₃ hp

theorem twoBand_slab_relative_positive (T : ℝ)
    {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m g : ℝ} (hg : |g| < m) (q : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x))
    {I : Type*} [DecidableEq I] (b : HilbertBasis I ℂ (Lp ℂ 2 (twoBandSlabMeasure T L₁ L₂ L₃))) :
    let hm := (abs_nonneg g).trans hg.le
    let U := twoBandSlabOperator true T hA hφ hm q g hσ h₁ h₂ h₃
    let V := twoBandSlabOperator false T hA hφ hm q g hσ h₁ h₂ h₃
    ∃ r : ℝ, 0 < r ∧ schurNuclearDet (fun i => V.adjoint (b i)) (fun i => U (b i)) = (r:ℂ) := by
  intro hm U V
  let c := fun n : ℕ => twoBandSlabClosedCycle T hA hφ hm q g hσ h₁ h₂ h₃ n / (n+1)
  obtain ⟨_,he,_⟩ := twoBand_slab_relative_cycle_value T hA hφ q hσ h₁ h₂ h₃ b hg
  change schurNuclearDet _ _ = Complex.exp (-(∑' n, c n)) at he
  have hc (n : ℕ) : conj (c n) = c n := by
    simp only [c,map_div₀,map_add,map_natCast,map_one,
      ←twoBand_slab_closed_cycle_real T hA hφ hm q g hσ h₁ h₂ h₃ hp n]
  let L := -(∑' n, c n)
  have hL : conj L = L := by simp only [L,map_neg,Complex.conj_tsum,hc]
  have hi : L.im = 0 := by have h := congrArg Complex.im hL; simp only [Complex.conj_im] at h; linarith
  have hr : (L.re:ℂ) = L := Complex.ext rfl (by simp [hi])
  exact ⟨Real.exp L.re,Real.exp_pos _,he.trans (by change Complex.exp L = _; rw [Complex.ofReal_exp,hr])⟩

end UV.SectorPlane

import UV.LocalFinishStopping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Vacuum test on a fixed sector plane. The sign is the boost orientation. -/
noncomputable section
open Real
namespace UV.CurrentBoost
variable {H F ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem boost_test (J : F → H → H) (K : ι → F → H → H)
    (Ω : H) (B : ι → F ≃ F) (U : ι → H → H) (η : ℝ) (neg : Bool)
    (inv : ∀ i,U i Ω = Ω) (hzero : ∀ i, U i 0=0)
    (cov : ∀ i f x, U i (J f x) =
      (((cosh η:ℂ) • J (B i f) + ((if neg then -sinh η else sinh η:ℝ):ℂ) • K i (B i f))) (U i x))
    (hv : ∀ f, J f Ω = 0) :
    (∀ i f, ((cosh η:ℂ) • J (B i f) +
       ((if neg then -sinh η else sinh η:ℝ):ℂ) • K i (B i f)) Ω =0) ∧
    (η ≠ 0 → ∀ i f, K i f Ω = 0) := by
  have t (i) (f) := cov i f Ω
  simp only [hv,hzero,inv] at t
  refine ⟨fun i f => (t i f).symm,?_⟩
  intro hη i f
  obtain ⟨g,rfl⟩ := (B i).surjective f
  have hz := (t i g).symm
  have hn : ((if neg then -sinh η else sinh η:ℝ):ℂ)≠0 := by
    rw [Ne,Complex.ofReal_eq_zero]
    cases neg <;> simp [Real.sinh_eq_zero,hη]
  simp only [Pi.add_apply,Pi.smul_apply,hv,smul_zero,zero_add] at hz
  exact (smul_eq_zero.mp hz).resolve_left hn
end UV.CurrentBoost

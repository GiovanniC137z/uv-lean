import UV.SelectionFinishDyson
import UV.WilsonPhotonProcess

/-! A single real Gaussian law reads out every chord in a word. The
finite list may include repeated features or opposite orientations.
No independence between the individual photon phases is imposed. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Real ProbabilityTheory UV.WilsonCharge Matrix
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Characteristic function of the product of the individual Wilson
phases in the same Gaussian realization. -/
theorem selection_joint_current (μ : Measure (E→ℝ))
    (hμ : IsProjectiveLimit (α:=fun _ => ℝ) μ (formCovariance E).family)
    {h : ℕ} (J : Fin h→E) (e : ℝ) :
    (∫ X,∏ i,Complex.exp (((e*X (J i):ℝ):ℂ)*Complex.I) ∂μ) =
      (exp (-(e^2*‖∑ i,J i‖^2)/2):ℂ) := by
  let a : Fin h→ℝ := fun _ => e
  let D : Matrix (Fin h) (Fin h) ℝ := fun i j => ⟪J i,J j⟫
  have form : a ⬝ᵥ (D *ᵥ a) = e^2*‖∑ i,J i‖^2 := by
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    simp only [dotProduct,mulVec,a,D,inner_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring
  have char : MarkedPhoton.photonCharacteristic ((formCovariance E).law J) a =
      Complex.exp (-((e^2*‖∑ i,J i‖^2:ℝ):ℂ)/2) :=
    (MarkedPhoton.projectionLaw_characteristic D ((formCovariance E).pos J) a).trans (by rw [form])
  rw [←osPositiveGaussian_projection (formCovariance E) μ hμ J,
    MarkedPhoton.photonCharacteristic,integral_map] at char
  · refine Eq.trans ?_ (char.trans ?_)
    · apply integral_congr_ae
      apply ae_of_all
      intro X
      simp only [dotProduct,a,Function.comp_apply,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  · exact (measurable_pi_lambda _ fun i => measurable_pi_apply (J i)).aemeasurable
  · fun_prop

/-- All finite signed current lists at once, read from one field law. -/
theorem selection_joint_realization (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ μ : Measure (E→ℝ), IsProjectiveLimit (α:=fun _ => ℝ) μ (formCovariance E).family ∧
    ∀ {Ω : Type} {h : ℕ} (J : Fin h→Ω→E) (B : Ω→ℝ) (e : ℝ) (ω : Ω),
    ((exp (-(e^2*B ω)):ℂ) *
      (∫ X,∏ i,Complex.exp (((e*X (J i ω):ℝ):ℂ)*Complex.I) ∂μ)).re =
      selectionGaussian J B e ω := by
  letI : Inhabited E := ⟨0⟩
  obtain ⟨μ,hμ,_⟩ := osPositiveGaussianProcess (formCovariance E)
  refine ⟨μ,hμ,?_⟩
  intro Ω h J B e ω
  rw [selection_joint_current μ hμ (fun i => J i ω),←Complex.ofReal_mul,Complex.ofReal_re,
    ←exp_add,selection_gaussian_value]
  unfold halfEnergy
  congr 1
  ring

end UV.SeamResummed

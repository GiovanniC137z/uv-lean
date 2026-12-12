import UV.LockedChannel
import UV.ScalarLineSide

/-! The common-height Feynman identity as an integral in the literal
quotient carrier, with the two running units evaluated after translation. -/
noncomputable section
open UV.Carrier MeasureTheory Set
open scoped ComplexConjugate
namespace UV.SectorPlane

theorem directed_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => directed (f x)) μ := by
  have h : Continuous directed := quotientCharacterIsometry.symm.continuous.comp
    directedEmbedding_continuous
  apply hf.norm.mono' (h.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    simp [quotient_character_norm,directed]

variable {E : Type*} [NormedAddCommGroup E]
variable (diamond : Plane E) (ε : Evolution) (h : Height)

def shiftedShell (k P : Fin 4 → ℝ) (m x : ℝ) :=
  feynmanLorentzSquare (fun i => k i - x * P i) -
    (m^2 - x * (1-x) * feynmanLorentzSquare P)

theorem Plane.directed_feynman (k P : Fin 4 → ℝ) (m : ℝ) :
    let F := fun x => diamond.poleInverse ε h (shiftedShell k P m x) ^ 2
    IntegrableOn F (Ioc 0 1) ∧
    diamond.poleInverse ε h (feynmanLorentzSquare k - m^2) *
      diamond.poleInverse ε h (feynmanLorentzSquare (fun i => P i - k i) - m^2) =
      ∫ x : ℝ in (0:ℝ)..1, F x := by
  intro F
  let b : ℝ := diamond.eta ε * (h:ℝ)
  let f := fun x => 1/(((shiftedShell k P m x:ℂ) + Complex.I*b)^2)
  have hc : Continuous f := by
    have hs : Continuous (shiftedShell k P m) := by
      unfold shiftedShell feynmanLorentzSquare
      fun_prop
    exact continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero _ (diamond.shifted_denominator_ne_zero ε h _))
  have hi : IntegrableOn f (Ioc 0 1) := hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : F = fun x => directed (f x) := by
    funext x
    unfold F f b
    rw [diamond.pole_inverse_complex,pow_two,←directed_mul,one_div,←pow_two,inv_pow]
  rw [he]
  refine ⟨directed_integrable hi,?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one,directed_integral hi,
    diamond.pole_inverse_complex,diamond.pole_inverse_complex,←directed_mul,
    ←mul_inv,←one_div,exact_finite_regulator_feynman_combination k P m (diamond.displacement_ne ε h),
    intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem Plane.running_pair_shift [NormedSpace ℝ E] (k P x : ℝ) (hk : k ≠ 0) (hP : P-k ≠ 0) :
    let l := k-x*P
    (diamond.runningUnit k hk : E) = axialSign (l+x*P) • (diamond.Ghat:E) ∧
    (diamond.runningUnit (P-k) hP : E) = axialSign ((1-x)*P-l) • (diamond.Ghat:E) := by
  intro l
  rw [show l+x*P = k by unfold l; ring,show (1-x)*P-l = P-k by unfold l; ring]
  exact ⟨rfl,rfl⟩

end UV.SectorPlane

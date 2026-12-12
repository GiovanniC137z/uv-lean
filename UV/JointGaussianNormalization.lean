import UV.JointGaussianBlocks
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A single normalization for the depth law. Joint measurability is a
domain condition on the chosen realization, as point evaluations on a
cylinder measure need not themselves be jointly measurable. -/
noncomputable section
open MeasureTheory Filter Real
open scoped RealInnerProductSpace
namespace UV.JointGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem exp_positive (f : Ω → ℝ) (hi : Integrable (fun x => exp (f x)) μ) :
    0 < ∫ x, exp (f x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hi]
  simp [Function.support,exp_ne_zero]

theorem normalizer {V : Ω → ℝ} (hv : Measurable V) (hn : ∀ᵐ x ∂μ, 0 ≤ V x) :
    Integrable (fun x => exp (-V x)) μ ∧
    (∫ x, exp (-V x) ∂μ) ∈ Set.Ioc (0:ℝ) 1 := by
  have hb : ∀ᵐ x ∂μ, exp (-V x) ≤ 1 := hn.mono fun _ h => exp_le_one_iff.mpr (by linarith)
  have hi : Integrable (fun x => exp (-V x)) μ := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    simpa only [Real.norm_of_nonneg (exp_pos _).le] using hb
  exact ⟨hi,exp_positive (fun x => -V x) hi,by
    simpa using integral_mono_ae hi (integrable_const (1:ℝ)) hb⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Type*} [MeasurableSpace D] {w : Measure D} [IsProbabilityMeasure w]

/-- The transpose T acts on the source. X is any jointly measurable
version of the free pairing with J + T(r)j. -/
theorem joint_bound (Q : OSPositiveCovariance H) {ν : Measure (H → ℝ)}
    (hν : IsProjectiveLimit (α := fun _ => ℝ) ν Q.family)
    (C : H →L[ℝ] H) (hc : ∀ u, Q.entry u u = ⟪u,C u⟫)
    (T : D → H →L[ℝ] H) (ht : ∀ᵐ r ∂w, ‖T r‖ ≤ 1) (J j : H)
    (V X : D × (H → ℝ) → ℝ) (hv : Measurable V) (hx : Measurable X)
    (hn : ∀ᵐ p ∂w.prod ν, 0 ≤ V p)
    (he : ∀ᵐ r ∂w, ∀ᵐ z ∂ν, X (r,z) = z (J + T r j)) :
    let f := fun p => exp (-V p + X p)
    Integrable f (w.prod ν) ∧
    (∫ p, f p ∂w.prod ν) = (∫ r, ∫ z, f (r,z) ∂ν ∂w) ∧
    (∫ p, f p ∂w.prod ν) ∈ Set.Ioc (0:ℝ) (exp (‖C‖*(‖J‖+‖j‖)^2/2)) := by
  classical
  haveI (I : Finset H) : IsProbabilityMeasure (Q.family I) :=
    @OSPositiveCovariance.law_probability _ Q I _ (Classical.decEq _) Subtype.val
  haveI : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let B := exp (‖C‖*(‖J‖+‖j‖)^2/2)
  let g := fun p => exp (X p)
  have mg : Measurable g := hx.exp
  have hg : ∀ᵐ r ∂w, Integrable (fun z => g (r,z)) ν ∧ (∫ z, g (r,z) ∂ν) ≤ B := by
    filter_upwards [ht,he] with r hr h
    let u := J + T r j
    have hu : ‖u‖ ≤ ‖J‖ + ‖j‖ := (norm_add_le _ _).trans
      (add_le_add_left ((T r).le_of_opNorm_le hr j |>.trans_eq (one_mul _)) _)
    have hb : Q.entry u u ≤ ‖C‖*(‖J‖+‖j‖)^2 := by
      rw [hc]
      calc
        _ ≤ ‖u‖ * ‖C u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖u‖ * (‖C‖ * ‖u‖) := mul_le_mul_of_nonneg_left (C.le_opNorm u) (norm_nonneg _)
        _ = ‖C‖ * ‖u‖^2 := by ring
        _ ≤ _ := by gcongr
    have heq : (fun z => g (r,z)) =ᵐ[ν] (fun z => exp (z u)) := h.mono fun _ e => congrArg exp e
    obtain ⟨hi,hi'⟩ := exponential Q hν u
    rw [integral_congr_ae heq,hi']
    exact ⟨hi.congr heq.symm,exp_le_exp.mpr (by linarith)⟩
  have ig : Integrable g (w.prod ν) := by
    refine (integrable_prod_iff mg.aestronglyMeasurable).mpr ⟨hg.mono fun _ h => h.1,?_⟩
    refine (integrable_const B).mono' mg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hg] with r h
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [g,Real.norm_of_nonneg (exp_pos _).le] using h.2
  have ib : (∫ p, g p ∂w.prod ν) ≤ B := by
    rw [integral_prod _ ig]
    simpa using integral_mono_ae ig.integral_prod_left (integrable_const B) (hg.mono fun _ h => h.2)
  intro f
  have hfg : f ≤ᵐ[w.prod ν] g := hn.mono fun p h => exp_le_exp.mpr (by linarith)
  have hi : Integrable f (w.prod ν) := by
    refine ig.mono' (by unfold f; fun_prop) ?_
    filter_upwards [hfg] with p h
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact h
  exact ⟨hi,integral_prod _ hi,exp_positive (fun p => -V p + X p) hi,
    (integral_mono_ae hi ig hfg).trans ib⟩

end UV.JointGaussian

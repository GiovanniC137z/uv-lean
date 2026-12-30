import UV.JointGaussianNormalization

/-! The bound at each depth, including the action of the true adjoint on
an interaction source in a second Hilbert space. No common exceptional
set in the free field is needed for the fixed-depth statement. -/

noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace UV.JointGaussian

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem fixed_bound (Q : OSPositiveCovariance H) {ν : Measure (H → ℝ)}
    (hν : IsProjectiveLimit (α := fun _ => ℝ) ν Q.family)
    (C : H →L[ℝ] H) (hc : ∀ u, Q.entry u u = ⟪u,C u⟫)
    (P : H →L[ℝ] Y) (hp : ‖P‖≤1) (J : H) (j : Y)
    {V : (H → ℝ) → ℝ} (hv : Measurable V) (hn : ∀ᵐ z ∂ν,0≤V z) :
    let f := fun z : H → ℝ => exp (-V z + z (J+ContinuousLinearMap.adjoint P j))
    Integrable f ν ∧
    (∫ z, f z ∂ν) ∈ Set.Ioc (0:ℝ) (exp (‖C‖*(‖J‖+‖j‖)^2/2)) := by
  intro f
  let u := J+ContinuousLinearMap.adjoint P j
  have ht : ‖ContinuousLinearMap.adjoint P‖≤1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hu : ‖u‖≤‖J‖+‖j‖ :=
    (norm_add_le _ _).trans
      (add_le_add_left (((ContinuousLinearMap.adjoint P).le_of_opNorm_le ht j).trans_eq (one_mul _)) _)
  have hb : Q.entry u u ≤ ‖C‖*(‖J‖+‖j‖)^2 := by
    rw [hc]
    calc
      _ ≤ ‖u‖*‖C u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖u‖*(‖C‖*‖u‖) := mul_le_mul_of_nonneg_left (C.le_opNorm u) (norm_nonneg _)
      _ = ‖C‖*‖u‖^2 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨hi,he⟩ := exponential Q hν u
  have hle : f ≤ᵐ[ν] (fun z => exp (z u)) := by
    filter_upwards [hn] with z hz
    exact exp_le_exp.mpr (add_le_of_nonpos_left (neg_nonpos.mpr hz))
  have hI : Integrable f ν := by
    refine hi.mono' (by unfold f; fun_prop) ?_
    simpa only [f,Real.norm_of_nonneg (exp_pos _).le] using hle
  haveI (I : Finset H) : IsProbabilityMeasure (Q.family I) :=
    @OSPositiveCovariance.law_probability _ Q I _ (Classical.decEq _) Subtype.val
  haveI : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ⟨hI,?_,(integral_mono_ae hI hi hle).trans (he.trans_le (exp_le_exp.mpr (by linarith)))⟩
  rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hI]
  simp [Function.support,exp_ne_zero]

end UV.JointGaussian

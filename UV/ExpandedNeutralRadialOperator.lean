import UV.ExpandedNeutralRadialKernel
import UV.ExpandedRadialOperatorPositive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The actual neutral Green inverse is a densely defined self-adjoint
operator. Its test action is the neutral radial differential expression,
and its genuine eigenfunctions satisfy the classical Dirichlet problem. -/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode
open UV.ExpandedNormalWord
open UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped InnerProductSpace ContDiff Topology

namespace UV.ExpandedNeutralRadial

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

theorem neutral_inverse_on_test (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    neutralGreenOperator (regularRadial _ (testExpression_continuous 0 u hu hsupp)) =
      regularRadial u hu.continuous := by
  let q := dirichletExpression 0 u
  have hq : Continuous q := testExpression_continuous 0 u hu hsupp
  let f := regularRadial q hq
  let w := neutralResponse f
  let G := neutralGreenGradient q
  have hW (x : ℝ) (hx : x ∈ Ioo 0 1) : w x = neutralGreenApplied q x :=
    neutralResponse_at_continuous f q hq (regularRadial_coe q hq) hx
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hfirst (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt w (G x) x := by
    apply (neutralGreen_solves q hq hx).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hW y hy
  have hsol := positivePotential_dirichlet_unique (fun x => 2 / x ^ 2)
    (fun x => w x - u x) (fun x => G x - deriv u x)
    (fun x hx => by have hx0 := hx.1; positivity)
    ((neutralResponse_continuous f).sub hu.continuous).continuousOn
    (by change neutralResponse f 0 - u 0 = 0
        rw [(neutralResponse_dirichlet f).1,
          image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl 0 (hsupp h).1), sub_self])
    (by change neutralResponse f 1 - u 1 = 0
        rw [(neutralResponse_dirichlet f).2,
          image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl 1 (hsupp h).2), sub_self])
    (fun x hx => (hfirst x hx).sub ((hu.differentiable (by simp)).differentiableAt.hasDerivAt))
    (fun x hx => by
      convert (neutralGreen_solves q hq hx).2.sub
        ((hu'.differentiable (by simp)).differentiableAt.hasDerivAt) using 1
      rw [← hW x hx]
      dsimp [q, dirichletExpression, potential]
      ring)
  apply Lp.ext
  filter_upwards [neutralGreenOperator_coe f, regularRadial_coe u hu.continuous,
    ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr ht hR
  exact hr.trans ((sub_eq_zero.mp (hsol r ⟨hR.1.le, hR.2⟩)).trans ht.symm)

theorem neutralGreenOperator_injective : Function.Injective neutralGreenOperator := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hL1 : Integrable (fun r => f r) radialMeasure := (Lp.memLp f).integrable (by norm_num)
  have htest := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hL1.locallyIntegrable.locallyIntegrableOn _) (fun u hu _ hU => by
      let ftest := regularRadial _ (testExpression_continuous 0 u hu hU)
      have hsym := neutralGreenOperator_symmetric ftest f
      change ⟪neutralGreenOperator ftest, f⟫_ℝ = ⟪ftest, neutralGreenOperator f⟫_ℝ at hsym
      rw [neutral_inverse_on_test u hu hU, hf, inner_zero_right, L2.inner_def] at hsym
      refine (integral_congr_ae ?_).trans hsym
      filter_upwards [regularRadial_coe u hu.continuous] with r hr
      simp [hr, mul_comm])
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  apply Lp.ext
  filter_upwards [htest, hmem, Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hs hz
  exact (hr hs).trans hz.symm

def neutralOperator : RealRadialL2 →ₗ.[ℝ] RealRadialL2 :=
  inverseOperator neutralGreenOperator neutralGreenOperator_injective

theorem neutralOperator_selfAdjoint : IsSelfAdjoint neutralOperator :=
  inverse_selfAdjoint _ neutralGreenOperator_injective neutralGreenOperator_symmetric

theorem neutralOperator_dense_domain : Dense (neutralOperator.domain : Set RealRadialL2) :=
  inverse_domain_dense _ neutralGreenOperator_injective neutralGreenOperator_symmetric

theorem neutralOperator_closed : neutralOperator.IsClosed := neutralOperator_selfAdjoint.isClosed

theorem neutralOperator_green (f : RealRadialL2) :
    neutralOperator (rangeVector neutralGreenOperator f) = f :=
  inverse_green _ neutralGreenOperator_injective f

theorem neutralGreen_operator (u : neutralOperator.domain) :
    neutralGreenOperator (neutralOperator u) = u :=
  green_inverse _ neutralGreenOperator_injective u

theorem neutralOperator_test_mem (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    regularRadial u hu.continuous ∈ neutralOperator.domain :=
  ⟨regularRadial _ (testExpression_continuous 0 u hu hsupp), neutral_inverse_on_test u hu hsupp⟩

theorem neutralOperator_on_test (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    neutralOperator ⟨regularRadial u hu.continuous, neutralOperator_test_mem u hu hsupp⟩ =
      regularRadial (dirichletExpression 0 u) (testExpression_continuous 0 u hu hsupp) := by
  apply neutralGreenOperator_injective
  rw [neutralGreen_operator]
  exact (neutral_inverse_on_test u hu hsupp).symm

theorem neutralGreen_classical_mode {e : ℝ} (he : e ≠ 0)
    (f : RealRadialL2) (hef : neutralGreenOperator f = e • f) :
    ∃ u g : ℝ → ℝ, Continuous u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ᵐ r ∂radialMeasure, f r = u r) ∧
      (∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r) ∧
      (∀ r ∈ Ioo 0 1, HasDerivAt g ((2 / r ^ 2 - e⁻¹) * u r) r) := by
  let u := fun r => neutralResponse f r / e
  let g := fun r => neutralGreenGradient u r / e
  have hC : Continuous u := (neutralResponse_continuous f).div_const e
  have hf : ∀ᵐ r ∂radialMeasure, f r = u r := by
    filter_upwards [neutralGreenOperator_coe f, Lp.coeFn_smul e f] with r hr hs
    rw [hef, hs, Pi.smul_apply, smul_eq_mul] at hr
    exact (eq_div_iff he).mpr ((mul_comm ..).trans hr)
  have H (r : ℝ) (hr : r ∈ Ioo 0 1) : neutralResponse f r = neutralGreenApplied u r :=
    neutralResponse_at_continuous f u hC hf hr
  obtain ⟨h₀, h₁⟩ := neutralResponse_dirichlet f
  refine ⟨u, g, hC, by simp [u, h₀], by simp [u, h₁], hf, ?_, ?_⟩
  · intro r hr
    have h := (neutralGreen_solves u hC hr).1.div_const e
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact congrArg (fun z : ℝ => z / e) (H x hx)
  · intro r hr
    have h := (neutralGreen_solves u hC hr).2.div_const e
    convert h using 1
    rw [← H r hr]
    dsimp [u]
    field_simp

theorem neutralGreen_eigenvalue_pos {e : ℝ} {f : RealRadialL2}
    (hf : f ≠ 0) (he : neutralGreenOperator f = e • f) : 0 < e := by
  have hen : e ≠ 0 := eigenvalue_ne_zero _ neutralGreenOperator_injective hf he
  obtain ⟨u, g, hC, h0, h1, hfu, hu, hg⟩ := neutralGreen_classical_mode hen f he
  by_contra! hneg
  have hq (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < 2 / x ^ 2 - e⁻¹ := by
    have hV : 0 < 2 / x ^ 2 := by have hx0 := hx.1; positivity
    linarith [inv_nonpos.mpr hneg]
  have hz := positivePotential_dirichlet_unique (fun x => 2 / x ^ 2 - e⁻¹)
    u g hq hC.continuousOn h0 h1 hu hg
  apply hf
  apply Lp.ext
  filter_upwards [hfu, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc,
    Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hR hZ
  exact hr.trans ((hz r ⟨hR.1.le, hR.2⟩).trans hZ.symm)

theorem neutralOperator_eigenbasis :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      (∀ i, 0 < e i) ∧
      (∀ i, neutralGreenOperator (b i) = e i • b i) ∧
      ∀ i, ∃ h : b i ∈ neutralOperator.domain,
        neutralOperator ⟨b i, h⟩ = (e i)⁻¹ • b i := by
  obtain ⟨ι, b, e, he⟩ := compact_symmetric_eigenbasis neutralGreenOperator
    neutralGreenOperator_compact neutralGreenOperator_symmetric
  have hp (i : ι) : 0 < e i := neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i)
  refine ⟨ι, b, e, hp, he, ?_⟩
  intro i
  exact ⟨eigenvector_mem_domain _ neutralGreenOperator_injective (ne_of_gt (hp i)) (he i),
    inverse_eigenvector _ neutralGreenOperator_injective (ne_of_gt (hp i)) (he i) _⟩

theorem neutralGreen_spectral_form {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) (f : RealRadialL2) :
    HasSum (fun i => e i * ⟪b i, f⟫_ℝ ^ 2) ⟪neutralGreenOperator f, f⟫_ℝ := by
  convert b.hasSum_inner_mul_inner (neutralGreenOperator f) f using 1
  funext i
  have hS := neutralGreenOperator_symmetric f (b i)
  change ⟪neutralGreenOperator f, b i⟫_ℝ = ⟪f, neutralGreenOperator (b i)⟫_ℝ at hS
  rw [hS, he, inner_smul_right, real_inner_comm f (b i)]
  ring

theorem neutralGreen_nonneg (f : RealRadialL2) :
    0 ≤ ⟪neutralGreenOperator f, f⟫_ℝ := by
  obtain ⟨ι, b, e, hp, he, _⟩ := neutralOperator_eigenbasis
  rw [← (neutralGreen_spectral_form b e he f).tsum_eq]
  exact tsum_nonneg (fun i => mul_nonneg (hp i).le (sq_nonneg _))

theorem neutralGreen_isPositive : neutralGreenOperator.IsPositive := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, LinearMap.isPositive_iff]
  exact ⟨neutralGreenOperator_symmetric, neutralGreen_nonneg⟩

theorem neutralOperator_nonneg (u : neutralOperator.domain) :
    0 ≤ ⟪neutralOperator u, (u : RealRadialL2)⟫_ℝ := by
  rw [← neutralGreen_operator u, real_inner_comm]
  exact neutralGreen_nonneg (neutralOperator u)

end UV.ExpandedNeutralRadial

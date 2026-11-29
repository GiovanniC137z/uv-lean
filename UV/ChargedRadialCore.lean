import UV.ChargedRadialBasis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The spectral form of the constructed radial Green operator on the
original smooth compactly supported test domain. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology ContDiff
namespace UV.ChargedBridge

def radialForm (j : ℝ) (u : ℝ → ℝ) :=
  ∫ r in Ioc (0:ℝ) 1, deriv u r^2 + potential j r*u r^2

/-- Conjugation by the radial square carries the quartic metric form to
the singular Schrödinger form. The cross term is the derivative of
2r³ψ², whose two endpoint contributions vanish on the test domain. -/
theorem quartic_metric_core (j : ℝ) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ Ioo 0 1) :
    radialForm j (fun r => r^2*ψ r) =
      ∫ r in Ioc (0:ℝ) 1, r^4*(deriv ψ r)^2 + j^2/r^4*(ψ r)^2 := by
  let raw := fun r : ℝ => r^4*(deriv ψ r)^2 + j^2/r^4*(ψ r)^2
  let boundary := fun r : ℝ => 2*r^3*(ψ r)^2
  let flux := fun r : ℝ => 6*r^2*(ψ r)^2 + 4*r^3*ψ r*deriv ψ r
  have D (r : ℝ) := (hψ.differentiable (by simp) r).hasDerivAt
  have hder := (contDiff_infty_iff_deriv.mp hψ).2.continuous
  have hC := hψ.continuous
  have hF : Continuous flux := by dsimp [flux]; fun_prop
  have hR : Continuous raw := by
    apply Continuous.add (by fun_prop) ?_
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      have hz : ψ =ᶠ[𝓝 (0:ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl _ (hs h).1)
      apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hz] with x hx
      change ψ x = 0 at hx
      simp [hx]
    · fun_prop (disch := positivity)
  have bd (r : ℝ) : HasDerivAt boundary (flux r) r := by
    convert (((hasDerivAt_id r).pow 3).const_mul 2).mul ((D r).pow 2) using 1
    dsimp [flux]
    ring
  have ho : ψ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).2)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun r _ => bd r) (hF.intervalIntegrable ..)
  simp only [intervalIntegral.integral_of_le zero_le_one] at hI
  have hI' : (∫ r in Ioc (0:ℝ) 1,flux r) = 0 := by simpa [boundary,ho] using hI
  unfold radialForm
  calc
    _ = ∫ r in Ioc (0:ℝ) 1, raw r+flux r := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hd := (((hasDerivAt_id r).pow 2).mul (D r)).deriv
      change deriv (fun x : ℝ => x^2*ψ x) r = _ at hd
      dsimp only
      rw [hd]
      dsimp [raw,flux,potential]
      field_simp [hr.1.ne']
      ring
    _ = _ := by
      rw [integral_add (hR.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hF.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self),hI',add_zero]

/-- The map ψ ↦ r²ψ is onto the smooth radial core as well as an
isometry from the quartic metric norm to the flat radial norm. -/
theorem quartic_core_onto (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ Ioo 0 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo 0 1 ∧
      (∀ r, r^2*ψ r=u r) ∧ (∫ r in Ioc (0:ℝ) 1,r^4*ψ r^2) = ∫ r in Ioc (0:ℝ) 1,u r^2 := by
  let ψ := fun r : ℝ => u r/r^2
  have hzero : 0 ∉ tsupport u := fun hr => lt_irrefl _ (hs hr).1
  have hψ : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hzero] with y hy
      change u y = 0 at hy
      simp [ψ,hy]
    · exact hu.contDiffAt.div (contDiffAt_id.pow 2) (pow_ne_zero _ hx)
  have hsψ : tsupport ψ ⊆ tsupport u := by
    apply closure_minimal _ (isClosed_tsupport u)
    intro r hr
    exact subset_tsupport u (show r ∈ Function.support u from fun h => hr (by simp [ψ,h]))
  have eq (r : ℝ) : r^2*ψ r = u r := by
    by_cases hr : r = 0
    · subst r; simp [image_eq_zero_of_notMem_tsupport hzero]
    · dsimp [ψ]; field_simp
  refine ⟨ψ,hψ,hsψ.trans hs,eq,?_⟩
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by dsimp only; rw [←eq r]; ring

private theorem core_form (c : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ Ioo 0 1) :
    ⟪regularRadial u hu.continuous,regularRadial _ (testExpression_continuous c u hu hs)⟫_ℝ =
      radialForm (3*c) u := by
  let D := dirichletExpression c u
  have hD : Continuous D := testExpression_continuous c u hu hs
  have h₁ := (contDiff_infty_iff_deriv.mp hu).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have hz : u 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hs h).1))
  have ho : u 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hs h).2))
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := 1)
    (u := u) (v := deriv u) (u' := deriv u) (v' := deriv (deriv u))
    (fun r _ => (hu.differentiable (by simp) r).hasDerivAt)
    (fun r _ => (h₁.differentiable (by simp) r).hasDerivAt)
    (h₁.continuous.intervalIntegrable ..) (h₂.continuous.intervalIntegrable ..)
  simp only [ho,hz,zero_mul,sub_zero,zero_sub,intervalIntegral.integral_of_le zero_le_one] at he
  have hp : Continuous (fun r => potential (3*c) r*u r^2) := by
    have hfun : (fun r => potential (3*c) r*u r^2) = fun r => (D r + deriv (deriv u) r)*u r := by
      funext r
      dsimp [D,dirichletExpression]
      ring
    rw [hfun]
    exact (hD.add h₂.continuous).mul hu.continuous
  have simplify (f : ℝ → ℝ) (h : Continuous f) : IntegrableOn f (Ioc (0:ℝ) 1) :=
    h.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsec := simplify _ (hu.continuous.mul h₂.continuous)
  rw [L2.inner_def,radialForm]
  have had : (fun r => ⟪(regularRadial u hu.continuous) r,(regularRadial D hD) r⟫_ℝ) =ᵐ[radialMeasure]
      (fun r => potential (3*c) r*u r^2 - u r*deriv (deriv u) r) := by
    filter_upwards [regularRadial_coe u hu.continuous,regularRadial_coe D hD] with r h1 h2
    simp [h1,h2,D,dirichletExpression]
    ring
  rw [integral_congr_ae had,integral_sub (simplify _ hp) hsec,
    integral_add (simplify _ (h₁.continuous.pow 2)) (simplify _ hp)]
  simp only [←pow_two] at he
  linarith only [he]

/-- In the complete radial Green basis the energy-coordinate series of
each original test function sums to its Dirichlet integral, with the
singular angular potential and boundary conditions both retained. -/
theorem compact_core_spectral_energy (J : AngularCharge) (b : ChargedBasis J) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ Ioo 0 1) :
    HasSum (fun i => b.energy i * ⟪b.basis i,regularRadial u hu.continuous⟫_ℝ^2)
      (radialForm (J:ℤ) u) := by
  let c := angularScale J
  let f := regularRadial u hu.continuous
  let F := regularRadial _ (testExpression_continuous c u hu hs)
  have inv := green_inverse_on_test (angularScale_pos J) u hu hs
  have form : ⟪f,F⟫_ℝ = radialForm (J:ℤ) u := by
    have eq : 3*c=|((J:ℤ):ℝ)| := by dsimp [c,angularScale]; ring
    simpa [eq,radialForm,potential] using core_form c u hu hs
  rw [←form]
  convert b.basis.hasSum_inner_mul_inner f F using 1
  funext i
  have he := (greenOperator_symmetric (angularScale_pos J)) (b.basis i) F
  change ⟪greenOperator (angularScale_pos J) (b.basis i),F⟫_ℝ =
    ⟪b.basis i,greenOperator (angularScale_pos J) F⟫_ℝ at he
  rw [b.eigen,show greenOperator (angularScale_pos J) F = f from inv,real_inner_smul_left] at he
  have hE : 0 < b.energy i := (by positivity : 0 < 2+((J:ℤ):ℝ)^2).trans (b.classicalMode i).energy_floor
  have hi : ⟪b.basis i,F⟫_ℝ = b.energy i * ⟪b.basis i,f⟫_ℝ := by
    rw [←he,←mul_assoc,mul_inv_cancel₀ hE.ne',one_mul]
  rw [hi,real_inner_comm f (b.basis i)]
  ring

end UV.ChargedBridge

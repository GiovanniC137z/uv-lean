import UV.ExpandedRadialOperatorForcingEnergy
import UV.ExpandedRadialOperatorHeatSemigroup
import UV.ExpandedRadialOperatorHeatConstruction
import UV.ContinueCollarBumpOperator
import Lean.Util.CollectAxioms

/-!
The actual operator and its spectral energy on smooth Dirichlet tests
which vanish near the singular endpoint. Such a test may have support
meeting the regular endpoint. In particular, the original normalized
annulus bump has the exact energy required by the inherited sharp
operator lower bound, including the case `2*h = 1`.
-/

noncomputable section BumpEnergy

open Set Filter MeasureTheory
open UV.CollarEigenmode UV.AdvanceCollarResonanceBump
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem dirichletExpression_continuous_of_zero_not_mem (c : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (h0 : 0 ∉ tsupport u) :
    Continuous (dirichletExpression c u) := by
  apply Continuous.sub _ ((contDiff_infty_iff_deriv.mp hu).2.continuous_deriv (by simp))
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hz := notMem_tsupport_iff_eventuallyEq.mp h0
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with r hr
    change u r = 0 at hr
    simp only [hr, mul_zero]
  · have hp : ContinuousAt (potential (3*c)) x := by
      unfold potential
      fun_prop (disch := positivity)
    exact hp.mul hu.continuous.continuousAt

theorem greenResponse_on_dirichlet_test {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (h0 : 0 ∉ tsupport u) (h1 : u 1 = 0) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      greenResponse c (regularRadial (dirichletExpression c u)
        (dirichletExpression_continuous_of_zero_not_mem c u hu h0)) r = u r := by
  let q := dirichletExpression c u
  have hq : Continuous q := dirichletExpression_continuous_of_zero_not_mem c u hu h0
  let f := regularRadial q hq
  let w := greenResponse c f
  let g := greenGradient c q
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hODE (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt w (g r) r ∧ HasDerivAt g (potential (3*c) r*w r-q r) r :=
    greenResponse_differential_equation hc q hq hr
  have hzero := positivePotential_dirichlet_unique (potential (3*c))
    (fun r => w r-u r) (fun r => g r-deriv u r)
    (fun r hr => by have hr0 : 0 < r := hr.1; unfold potential; positivity)
    ((greenResponse_continuous hc f).sub hu.continuous).continuousOn
    (by change greenResponse c f 0-u 0 = 0
        rw [(greenResponse_dirichlet c f).1, image_eq_zero_of_notMem_tsupport h0, sub_self])
    (by change greenResponse c f 1-u 1 = 0
        rw [(greenResponse_dirichlet c f).2, h1, sub_self])
    (fun r hr => (hODE r hr).1.sub
      ((hu.differentiable (by simp)).differentiableAt.hasDerivAt))
    (fun r hr => by
      convert (hODE r hr).2.sub
        ((hu'.differentiable (by simp)).differentiableAt.hasDerivAt) using 1
      dsimp only [q, dirichletExpression]
      ring)
  intro r hr
  exact sub_eq_zero.mp (hzero r hr)

theorem green_inverse_on_dirichlet_test {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (h0 : 0 ∉ tsupport u) (h1 : u 1 = 0) :
    greenOperator hc (regularRadial (dirichletExpression c u)
      (dirichletExpression_continuous_of_zero_not_mem c u hu h0)) =
        regularRadial u hu.continuous := by
  apply Lp.ext
  filter_upwards [greenOperator_coe hc (regularRadial (dirichletExpression c u)
      (dirichletExpression_continuous_of_zero_not_mem c u hu h0)),
    regularRadial_coe u hu.continuous,
    ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hG hu' hr
  exact hG.trans ((greenResponse_on_dirichlet_test hc u hu h0 h1 r
    ⟨hr.1.le, hr.2⟩).trans hu'.symm)

theorem dirichlet_test_energy_pairing {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (h0 : 0 ∉ tsupport u) (h1 : u 1 = 0) :
    radialEnergy c u =
      ⟪regularRadial (dirichletExpression c u)
          (dirichletExpression_continuous_of_zero_not_mem c u hu h0),
        regularRadial u hu.continuous⟫_ℝ := by
  let q := dirichletExpression c u
  have hq : Continuous q := dirichletExpression_continuous_of_zero_not_mem c u hu h0
  let w := greenResponse c (regularRadial q hq)
  have hw (r : ℝ) (hr : r ∈ Icc 0 1) : w r = u r :=
    greenResponse_on_dirichlet_test hc u hu h0 h1 r hr
  have henergy := continuousForcing_energy hc q hq
  rw [green_inverse_on_dirichlet_test hc u hu h0 h1] at henergy
  have hEq : radialEnergy c u = radialEnergy c w := by
    unfold radialEnergy
    apply integral_congr_ae
    have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
      rw [radial_measure_eq_open]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem] with r hr
    have hlocal : w =ᶠ[𝓝 r] u := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hw s ⟨hs.1.le, hs.2.le⟩
    rw [hlocal.deriv_eq, hw r ⟨hr.1.le, hr.2.le⟩]
  exact hEq.trans henergy

theorem complex_dirichlet_test_mem {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (h0 : 0 ∉ tsupport u) (h1 : u 1 = 0) :
    complexEmbed (regularRadial u hu.continuous) ∈ (complexRadialOperator hc).domain := by
  refine ⟨complexEmbed (regularRadial (dirichletExpression c u)
    (dirichletExpression_continuous_of_zero_not_mem c u hu h0)), ?_⟩
  change complexGreen hc (complexEmbed (regularRadial (dirichletExpression c u) _)) = _
  rw [complexGreen_complexEmbed, green_inverse_on_dirichlet_test hc u hu h0 h1]

theorem complexRadialOperator_on_dirichlet_test {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (h0 : 0 ∉ tsupport u) (h1 : u 1 = 0) :
    complexRadialOperator hc ⟨complexEmbed (regularRadial u hu.continuous),
      complex_dirichlet_test_mem hc u hu h0 h1⟩ =
        complexEmbed (regularRadial (dirichletExpression c u)
          (dirichletExpression_continuous_of_zero_not_mem c u hu h0)) := by
  apply complexGreen_injective hc
  rw [complexGreen_radialOperator, complexGreen_complexEmbed,
    green_inverse_on_dirichlet_test hc u hu h0 h1]

theorem complexRadialOperator_dirichlet_test_energy {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (h0 : 0 ∉ tsupport u) (h1 : u 1 = 0) :
    (⟪complexRadialOperator hc ⟨complexEmbed (regularRadial u hu.continuous),
        complex_dirichlet_test_mem hc u hu h0 h1⟩,
      complexEmbed (regularRadial u hu.continuous)⟫_ℂ).re = radialEnergy c u := by
  rw [complexRadialOperator_on_dirichlet_test hc u hu h0 h1, inner_complexEmbed, Complex.ofReal_re]
  exact (dirichlet_test_energy_pairing hc u hu h0 h1).symm

theorem radialBump_eq_complexEmbed (h : ℝ) :
    radialBump h = complexEmbed (regularRadial (resonanceBump h)
      (resonance_bump_smooth h).continuous) := by
  apply Lp.ext
  filter_upwards [radialBump_coe h,
    complexEmbed_coe (regularRadial (resonanceBump h) (resonance_bump_smooth h).continuous),
    regularRadial_coe (resonanceBump h) (resonance_bump_smooth h).continuous]
    with r hb he hr
  rw [hb, he, hr]

theorem resonanceBump_zero_not_mem_tsupport {h : ℝ} (hh : 0 < h) :
    0 ∉ tsupport (resonanceBump h) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [Iio_mem_nhds hh] with r hr
  apply resonance_bump_zero_off_support hh
  intro hs
  exact (not_lt_of_ge hr.le) hs.1

theorem actual_radialBump_spectral_energy {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    {h : ℝ} (hh : 0 < h) (h₂ : 2*h ≤ 1) :
    HasSum (fun i => (e i)⁻¹ * ‖(complexRadialBasis b).repr (radialBump h) i‖^2)
      (dirichletEnergy (3*c) (resonanceBump h)) := by
  have hu := resonance_bump_smooth h
  have h0 := resonanceBump_zero_not_mem_tsupport hh
  have h1 : resonanceBump h 1 = 0 := resonance_bump_zero_off_support hh
    (fun hr => (not_lt_of_ge h₂) hr.2)
  let u : (complexRadialOperator hc).domain :=
    ⟨complexEmbed (regularRadial (resonanceBump h) hu.continuous),
      complex_dirichlet_test_mem hc (resonanceBump h) hu h0 h1⟩
  have hsum := radial_operator_form_spectral_energy hc (complexRadialBasis b) e
    (fun i => (greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)).ne')
    (complexGreen_basis hc b e he) u
  rw [radialForm_represents_operator] at hsum
  change HasSum (fun i => (e i)⁻¹ *
    ‖(complexRadialBasis b).repr (complexEmbed (regularRadial (resonanceBump h) hu.continuous)) i‖^2)
    (⟪complexRadialOperator hc u,
      complexEmbed (regularRadial (resonanceBump h) hu.continuous)⟫_ℂ).re at hsum
  have hE : (⟪complexRadialOperator hc u,
      complexEmbed (regularRadial (resonanceBump h) hu.continuous)⟫_ℂ).re =
      dirichletEnergy (3*c) (resonanceBump h) :=
    complexRadialOperator_dirichlet_test_energy hc (resonanceBump h) hu h0 h1
  rw [hE] at hsum
  rw [← radialBump_eq_complexEmbed h] at hsum
  exact hsum

/-- The existing sharp bump lower bound now applies to the actual
charged heat operator with its spectral-energy premise discharged.
The displayed weight lower bound is an explicit remaining input. -/
theorem actual_weighted_heat_operator_lower {ι : Type*} {c a : ℝ}
    (hc : 0 < c) (ha : 0 < a)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (A : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2) (Z : ℝ → ℝ)
    (hZ : ∀ r ∈ Ioc (0 : ℝ) 1,
      Real.exp (a/r^2*UV.ResumeCollarSpectral.durationLog r^3) ≤ Z r)
    (hweight : ∀ t, 0 < t → ∀ x, ∀ᵐ r ∂radialMeasure,
      A t x r = (Real.sqrt (Z r) : ℂ)*complexRadialHeat hc b e he t x r) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < ‖A t‖^2 ∧ k*UV.ResumeCollarSpectral.collarScale t ≤ Real.log (‖A t‖^2) := by
  apply weighted_heat_operator_lower (complexRadialBasis b)
    (complexRadialHeat hc b e he) A (fun i => (e i)⁻¹) (3*c) Z ha
    (fun i => (inv_pos.mpr (greenOperator_eigenvalue_pos hc
      (b.orthonormal.ne_zero i) (he i))).le) hZ
  · intro t ht x i
    rw [complexRadialHeat_repr, heatCoefficient_of_nonneg _ ht.le, neg_mul]
  · exact hweight
  · intro h hh h₂
    exact actual_radialBump_spectral_energy hc b e he hh h₂

end UV.ExpandedRadialOperator

end BumpEnergy

/-! The sharp bare upper scale follows directly from the actual
two-scale diagonal bound. This avoids introducing an eigenvalue-ordering
or Weyl-counting premise. -/

noncomputable section BareUpper

open Set Filter MeasureTheory
open UV.CollarEigenmode UV.ResumeCollarSpectral
open UV.ContinueCollarHSIdentity (radialMeasure collarHSSq)
open scoped ENNReal InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem logWeight_heat_phase_upper {A d : ℝ} (hA : 0 ≤ A) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r ∈ Ioc (0 : ℝ) 1,
      logWeight A r - t*(d/r^8) ≤ C*collarScale t := by
  obtain ⟨C, hC, hopt⟩ := collar_exponent_upper (div_nonneg hA hd.le)
  refine ⟨d*C, mul_nonneg hd.le hC, ?_⟩
  intro t ht ht1 r hr
  let x : ℝ := (r^8)⁻¹
  have hx1 : 1 ≤ x := (one_le_inv₀ (pow_pos hr.1 8)).mpr
    (pow_le_one₀ hr.1.le hr.2)
  have hxroot : x ^ (1/4 : ℝ) = (r^2)⁻¹ := by
    dsimp only [x]
    rw [Real.inv_rpow (pow_nonneg hr.1.le 8)]
    congr 1
    rw [← Real.rpow_natCast_mul hr.1.le]
    norm_num
  have hxlog : Real.log x = -8*Real.log r := by
    simp only [x, Real.log_inv, Real.log_pow]
    ring
  have hL0 : 0 ≤ 1-Real.log r := by linarith [Real.log_nonpos hr.1.le hr.2]
  have hL : 1-Real.log r ≤ 1+Real.log x := by
    rw [hxlog]
    linarith [Real.log_nonpos hr.1.le hr.2]
  have hweight : logWeight A r ≤ A*x^(1/4 : ℝ)*(1+Real.log x)^3 := by
    rw [logWeight, hxroot, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL 3)
      (mul_nonneg hA (inv_nonneg.mpr (sq_nonneg r)))
  calc
    _ ≤ A*x^(1/4 : ℝ)*(1+Real.log x)^3-t*(d/r^8) :=
      sub_le_sub_right hweight _
    _ = d*((A/d)*x^(1/4 : ℝ)*(1+Real.log x)^3-t*x) := by
      dsimp only [x]
      field_simp [hd.ne', hr.1.ne']
    _ ≤ d*(C*collarScale t) := mul_le_mul_of_nonneg_left (hopt t x ht ht1 hx1) hd.le
    _ = _ := by ring

theorem short_collar_scale_bounds {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    1 ≤ collarScale t ∧ -Real.log t ≤ collarScale t := by
  have hL : 1 ≤ durationLog t := by
    unfold durationLog
    linarith [abs_nonneg (Real.log t)]
  have hp : 1 ≤ t ^ (-1/3 : ℝ) := by
    rw [← Real.rpow_zero t]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have hpow : 1 ≤ durationLog t ^ 4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 4
  have hS : 1 ≤ collarScale t := by
    unfold collarScale
    simpa only [one_mul] using mul_le_mul hp hpow zero_le_one
      (Real.rpow_nonneg ht.le (-1/3))
  refine ⟨hS, ?_⟩
  have hcube : 1 ≤ durationLog t ^ 3 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 3
  have hL4 : durationLog t ≤ durationLog t ^ 4 := by
    calc
      _ = durationLog t*1 := by ring
      _ ≤ durationLog t*durationLog t^3 :=
        mul_le_mul_of_nonneg_left hcube (zero_le_one.trans hL)
      _ = _ := by ring
  calc
    _ ≤ durationLog t := by
      unfold durationLog
      linarith [neg_le_abs (Real.log t)]
    _ ≤ durationLog t^4 := hL4
    _ ≤ collarScale t := by
      unfold collarScale
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp
        (pow_nonneg (zero_le_one.trans hL) 4)

theorem actual_bare_weighted_diagonal_upper {ι : Type*} {c A : ℝ}
    (hc : 0 < c) (hA : 0 < A)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (hF : ∀ r ∈ Ioc (0 : ℝ) 1, F r ≤ Real.exp (logWeight A r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r ∈ Ioc (0 : ℝ) 1,
      F r*spectralHeatDiagonal c b e (2*t) r ≤ Real.exp (C*collarScale t) := by
  obtain ⟨C₀, hC₀, hdiag⟩ := actual_heat_diagonal_global_two_scale_bound hc b e he
  let p := 7*c/8
  let d := 27*c^2/1024
  have hp : 0 < p := by dsimp only [p]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨M, hM, henv⟩ := logWeight_subcubic_envelope hA hp
  obtain ⟨K, hK, hphase⟩ := logWeight_heat_phase_upper hA.le hd
  let B := (C₀+1)*(M+1)
  have hB : 0 < B := by dsimp only [B]; positivity
  let C := |Real.log B|+4+K
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t ht ht1 r hr
  have hS := short_collar_scale_bounds ht ht1
  have hfirst : Real.exp (logWeight A r)*Real.exp (-p/r^3) ≤ M := by
    calc
      _ ≤ (M*Real.exp (p/r^3))*Real.exp (-p/r^3) :=
        mul_le_mul_of_nonneg_right (henv r hr) (Real.exp_nonneg _)
      _ = M := by
        rw [mul_assoc, ← Real.exp_add,
          show p/r^3 + -p/r^3 = 0 by ring, Real.exp_zero, mul_one]
  have hsecond : Real.exp (logWeight A r)*Real.exp (-(t*(d/r^8))) ≤
      Real.exp (K*collarScale t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa only [sub_eq_add_neg] using hphase t ht ht1 r hr
  have hE : 1 ≤ Real.exp (K*collarScale t) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hK (zero_le_one.trans hS.1))
  have hsum : M+Real.exp (K*collarScale t) ≤ (M+1)*Real.exp (K*collarScale t) := by
    have h := mul_le_mul_of_nonneg_left hE hM.le
    nlinarith only [h]
  have hCB : C₀*(M+1) ≤ B := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hlog : Real.log B-4*Real.log t+K*collarScale t ≤ C*collarScale t := by
    have hLB : Real.log B ≤ |Real.log B| *collarScale t :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hS.1)
    dsimp only [C]
    nlinarith only [hLB, hS.2]
  calc
    _ ≤ Real.exp (logWeight A r)*((C₀/t^4)*
        (Real.exp (-p/r^3)+Real.exp (-(t*(d/r^8))))) :=
      mul_le_mul (hF r hr) (hdiag t ht r hr)
        (spectralHeatDiagonal_nonneg c b e (2*t) r) (Real.exp_nonneg _)
    _ = (C₀/t^4)*(Real.exp (logWeight A r)*Real.exp (-p/r^3)+
        Real.exp (logWeight A r)*Real.exp (-(t*(d/r^8)))) := by ring
    _ ≤ (C₀/t^4)*(M+Real.exp (K*collarScale t)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
        (div_nonneg hC₀ (pow_nonneg ht.le 4))
    _ ≤ (C₀/t^4)*((M+1)*Real.exp (K*collarScale t)) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hC₀ (pow_nonneg ht.le 4))
    _ = (C₀*(M+1)/t^4)*Real.exp (K*collarScale t) := by ring
    _ ≤ (B/t^4)*Real.exp (K*collarScale t) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hCB (pow_nonneg ht.le 4)) (Real.exp_nonneg _)
    _ = Real.exp (Real.log B-4*Real.log t+K*collarScale t) := by
      have hfour := Real.exp_nat_mul (Real.log t) 4
      norm_num only [Nat.cast_ofNat, Real.exp_log ht] at hfour
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hB, hfour]
    _ ≤ _ := Real.exp_le_exp.mpr hlog

/-- The actual weighted operator has the sharp Hilbert–Schmidt
logarithmic upper order. The literal spatial growth hypothesis is the
only weight assumption; no spectral counting bound is supplied. -/
theorem exists_actual_bare_collar_sharp_upper {ι : Type*} {c A : ℝ}
    (hc : 0 < c) (hA : 0 < A)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F radialMeasure)
    (hFb : ∀ r ∈ Ioc (0 : ℝ) 1, ‖F r‖^2 ≤ Real.exp (logWeight A r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ T : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
        (∀ x, ∀ᵐ r ∂radialMeasure, T x r = F r*complexRadialHeat hc b e he t x r) ∧
        Summable (fun i => ‖T (complexRadialBasis b i)‖^2) ∧
        ‖T‖^2 ≤ Real.exp (C*collarScale t) ∧
        (∑' i, ‖T (complexRadialBasis b i)‖^2) ≤ Real.exp (C*collarScale t) ∧
        Real.log (∑' i, ‖T (complexRadialBasis b i)‖^2) ≤ C*collarScale t := by
  obtain ⟨C, hC, hbound⟩ :=
    actual_bare_weighted_diagonal_upper hc hA b e he (fun r => ‖F r‖^2) hFb
  refine ⟨C, hC, ?_⟩
  intro t ht ht1
  obtain ⟨T, hT, hTs, hNorm, hHS⟩ :=
    exists_log_growth_weighted_complexRadialHeat hc hA ht b e he F hF hFb
  have hI := log_growth_weighted_heat_integrable hc hA ht b e he F hF hFb
  have hconst : Integrable (fun _r : ℝ => Real.exp (C*collarScale t)) radialMeasure :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIntegral : (∫ r, ‖F r‖^2*spectralHeatDiagonal c b e (2*t) r ∂radialMeasure) ≤
      Real.exp (C*collarScale t) := by
    have h := integral_mono_ae hI hconst (by
      filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
      exact hbound t ht ht1 r hr)
    simpa only [integral_const, Measure.real, radialMeasure, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      one_smul] using h
  have hHSupper := hHS.trans (ENNReal.ofReal_le_ofReal hIntegral)
  rw [collarHSSq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun i => sq_nonneg ‖T (complexRadialBasis b i)‖) hTs] at hHSupper
  have hsum : (∑' i, ‖T (complexRadialBasis b i)‖^2) ≤ Real.exp (C*collarScale t) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hHSupper
  refine ⟨T, hT, hTs, hNorm.trans hIntegral, hsum, ?_⟩
  by_cases hz : (∑' i, ‖T (complexRadialBasis b i)‖^2) = 0
  · rw [hz, Real.log_zero]
    exact mul_nonneg hC.le (zero_le_one.trans (short_collar_scale_bounds ht ht1).1)
  · have hp : 0 < ∑' i, ‖T (complexRadialBasis b i)‖^2 :=
      lt_of_le_of_ne (tsum_nonneg (fun i => sq_nonneg _)) (Ne.symm hz)
    exact (Real.log_le_log hp hsum).trans_eq (Real.log_exp _)

end UV.ExpandedRadialOperator

end BareUpper

run_cmd do
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedRadialOperator.dirichletExpression_continuous_of_zero_not_mem,
    `UV.ExpandedRadialOperator.greenResponse_on_dirichlet_test,
    `UV.ExpandedRadialOperator.green_inverse_on_dirichlet_test,
    `UV.ExpandedRadialOperator.dirichlet_test_energy_pairing,
    `UV.ExpandedRadialOperator.complex_dirichlet_test_mem,
    `UV.ExpandedRadialOperator.complexRadialOperator_on_dirichlet_test,
    `UV.ExpandedRadialOperator.complexRadialOperator_dirichlet_test_energy,
    `UV.ExpandedRadialOperator.radialBump_eq_complexEmbed,
    `UV.ExpandedRadialOperator.resonanceBump_zero_not_mem_tsupport,
    `UV.ExpandedRadialOperator.actual_radialBump_spectral_energy,
    `UV.ExpandedRadialOperator.actual_weighted_heat_operator_lower,
    `UV.ExpandedRadialOperator.logWeight_heat_phase_upper,
    `UV.ExpandedRadialOperator.short_collar_scale_bounds,
    `UV.ExpandedRadialOperator.actual_bare_weighted_diagonal_upper,
    `UV.ExpandedRadialOperator.exists_actual_bare_collar_sharp_upper]
  for name in roots do
    unless env.contains name do throwError "Missing actual bump-energy declaration {name}"
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unapproved actual bump-energy axiom {dependency}"
  Lean.logInfo m!"Actual bump-energy roots passed: {roots.size} declarations"
  Lean.logInfo m!"Actual bump-energy transitive axioms: {state.axioms.toList}"

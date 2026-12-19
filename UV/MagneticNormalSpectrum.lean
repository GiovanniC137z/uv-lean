import UV.MagneticPreparation
import UV.ExpandedNormalWordHeatAssembly

/-! The normal heat in complex spectral coordinates. Use the canonical
neutral and charged Green bases, retaining the full integer tower. -/
noncomputable section
open Filter Real Set MeasureTheory
open UV.ExpandedNormalWord UV.ExpandedRadialOperator
open scoped Topology InnerProductSpace
namespace UV.ContinueNormalHolonomy

abbrev ModeIndex := Σ j : ℤ, canonicalNormalWordSpectra.index j
abbrev ModeSpace := ℓ²(ModeIndex, ℂ)

def modes : HilbertBasis ModeIndex ℂ ModeSpace := ⟨LinearIsometryEquiv.refl _ _⟩

def modeRate (i : ModeIndex) : ℝ :=
  ((canonicalNormalWordSpectra.data i.1).eigenvalue i.2)⁻¹

theorem modeRate_pos (i : ModeIndex) : 0 < modeRate i :=
  inv_pos.mpr ((canonicalNormalWordSpectra.data i.1).eigenvalue_pos i.2)

private def heatWeight (t : ℝ) (i : ModeIndex) : ℂ :=
  (Real.exp (-(max t 0 * modeRate i)) : ℂ)

private theorem heatWeight_bound (t : ℝ) (i : ModeIndex) : ‖heatWeight t i‖ ≤ 1 := by
  rw [heatWeight,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (modeRate_pos i).le))

/-- Extended constantly for negative times. -/
def normalModeHeat (t : ℝ) : ModeSpace →L[ℂ] ModeSpace :=
  spectralMultiplier modes (heatWeight t) (heatWeight_bound t)

theorem normalModeHeat_entry {t : ℝ} (ht : 0 ≤ t) (x : ModeSpace) (i : ModeIndex) :
    normalModeHeat t x i = (Real.exp (-(t*modeRate i)) : ℂ) * x i := by
  have h := spectralMultiplier_repr modes (heatWeight t) (heatWeight_bound t) x i
  simpa [heatWeight,max_eq_left ht,modes,normalModeHeat] using h

theorem normalModeHeat_contracts (t : ℝ) : ‖normalModeHeat t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact spectralMultiplier_norm modes _ _ x

theorem normalModeHeat_continuous (x : ModeSpace) :
    Continuous (fun t => normalModeHeat t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply spectralMultiplier_tendsto modes heatWeight (heatWeight t)
    heatWeight_bound (heatWeight_bound t)
  intro i
  exact (show Continuous (fun u => heatWeight u i) by unfold heatWeight; fun_prop).continuousAt

theorem normalModeHeat_limit (x : ModeSpace) :
    Tendsto (fun t => normalModeHeat t x) (𝓝[>] 0) (𝓝 x) := by
  have h0 : normalModeHeat 0 = ContinuousLinearMap.id ℂ ModeSpace := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    rw [normalModeHeat_entry le_rfl]
    simp
  simpa [h0] using (normalModeHeat_continuous x).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))

variable {ι : Type*}

/-- The nonzero coefficient seen by an arbitrary fixed preparation in
the concrete normal spectrum. No regularity or decay of its basis
vectors in the angular or radial indices is required. -/
theorem normalMode_divergence {p : ι → ℝ} (hs : Summable p) (hp : ∀ i, 0 ≤ p i)
    (hne : ∃ i, 0 < p i) {v : ι → ModeSpace} (hv : ∀ i, ‖v i‖=1) {T : ℝ} (hT : 0<T) :
    ¬ IntegrableOn (fun t => scalarMagneticQuadratic * prepared p v (normalModeHeat t) / t)
      (Ioc 0 T) :=
  prepared_divergence hs hp hne hv (fun t _ => normalModeHeat_contracts t) normalModeHeat_limit hT

theorem normalMode_log_estimate [Countable ι] {p : ι → ℝ} (hs : Summable p)
    {v : ι → ModeSpace} (hv : ∀ i, ‖v i‖=1) {η : ℝ} (hη : 0<η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 < x → x ≤ y → y < δ →
      |(∫ t in Ioc x y, scalarMagneticQuadratic * prepared p v (normalModeHeat t) / t) -
        scalarMagneticQuadratic * (∑' i, p i) * Real.log (y/x)| ≤ η * Real.log (y/x) := by
  apply prepared_log_estimate hs hv (fun t _ => normalModeHeat_contracts t) normalModeHeat_limit _ hη
  intro w
  exact (Complex.continuous_re.comp (continuous_const.inner (𝕜:=ℂ)
    (normalModeHeat_continuous w))).measurable


/-- Product with constant positive horizontal diffusivity. -/
def productLoss (t κ b : ℝ) : ModeSpace →L[ℂ] ModeSpace :=
  scalarMagneticLoss b (κ*t) • normalModeHeat t

/-- The whole tower of horizontal levels summed in operator norm, with
the two free directions and degeneracy per area included. -/
theorem product_landau_sum {b κ t : ℝ} (hb : b ≠ 0) (hκ : 0<κ) (ht : 0<t) :
    HasSum (fun n : ℕ =>
      (|b| / (2*π) * exp (-((2*(n:ℝ)+1) * (|b| * (κ*t)))) / (4*π*(κ*t))) • normalModeHeat t)
      ((1 / (4*π*(κ*t))^2) • normalModeHeat t - productLoss t κ b) := by
  let x := |b| * (κ*t)
  have hx : 0<x := by unfold x; positivity
  have hg : Summable (fun n : ℕ => exp (-((2*(n:ℝ)+1)*x))) := by
    apply ((summable_geometric_of_lt_one (exp_nonneg _)
      (exp_lt_one_iff.mpr (by linarith : -2*x < 0))).mul_left (exp (-x))).congr
    intro j
    dsimp
    rw [←exp_nat_mul,←exp_add]
    congr 1
    ring
  rw [productLoss,scalarMagneticLoss,scalarMagneticDiagonal_zero,
    scalarMagneticDiagonal_landau hb (mul_pos hκ ht),sub_smul,sub_sub_cancel]
  exact (((hg.hasSum.mul_left _).div_const _).smul_const (normalModeHeat t))

private def productEndpoints {κ t : ℝ} (hκ : 0<κ) (ht : 0<t) :
    MagneticEndpoints (Measure.dirac ()) (fun _ => κ*t) (κ*t) (normalModeHeat t)
      (productLoss t κ) where
  clock_meas := measurable_const
  clock_range := ae_of_all _ fun _ => ⟨mul_pos hκ ht,le_rfl⟩
  amp v w _ := ⟪v,normalModeHeat t w⟫_ℂ
  int_amp _ _ := integrable_const _
  contraction v w := by
    simp only [integral_dirac]
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left (spectralMultiplier_norm modes _ _ _) (norm_nonneg _)
  zero_field _ _ := by rw [integral_dirac]
  loss b v w := by
    rw [integral_dirac,productLoss,ContinuousLinearMap.smul_apply,←Complex.coe_smul,
      inner_smul_right,Complex.real_smul]

theorem product_quadratic {κ t : ℝ} (hκ : 0<κ) (ht : 0<t) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • productLoss t κ b) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic • normalModeHeat t)) :=
  endpoint_quadratic_norm (productEndpoints hκ ht)

theorem product_prepared {κ : ℝ} (hκ : 0<κ) {p : ι → ℝ} (hs : Summable p)
    (hp : ∀ i, 0 ≤ p i) (hne : ∃ i, 0 < p i)
    {v : ι → ModeSpace} (hv : ∀ i, ‖v i‖=1) {T : ℝ} (hT : 0<T) :
    (∀ t : ℝ, 0<t → Tendsto (fun b => prepared p v (productLoss t κ b) / b^2) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t)))) ∧
    (∀ b : ℝ, Tendsto (fun t => prepared p v (productLoss t κ b)) (𝓝[>] 0)
      (𝓝 (scalarMagneticQuadratic * b^2 * ∑' i, p i))) ∧
    ¬ IntegrableOn (fun t => scalarMagneticQuadratic * prepared p v (normalModeHeat t) / t)
      (Ioc 0 T) := by
  refine ⟨fun t ht => prepared_quadratic (productEndpoints hκ ht) hs hv,?_,
    normalMode_divergence hs hp hne hv hT⟩
  exact prepared_fixed_field (W := fun t => productLoss t κ) (C:=κ)
    (ν := fun _ => Measure.dirac ()) (s := fun t _ => κ*t) hs hv
    (fun _ ht => productEndpoints hκ ht) normalModeHeat_limit

end UV.ContinueNormalHolonomy

import UV.OpticalCurrentBox
import UV.ContinueTwoBandGradedFourierLink
import UV.HeatLinkChargedMarks

/-! Exact first variation of the straight Wilson link of the optical
degree-one spatial Dirac symbol, in the physical positive Fourier
convention, including the same radial and harmonic measurement. -/
noncomputable section
namespace UV.OpticalCurrentCone
open Real MeasureTheory Set UV.SectorPlane
open scoped Matrix.Norms.L2Operator SchwartzMap InnerProductSpace ContDiff

def spatialAlpha : Three →L[ℝ] DiracMatrix :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => diracSlash (thinSpatialPoint 0 q)
    map_add' := fun p q => by
      have eq : thinSpatialPoint 0 (p+q)=thinSpatialPoint 0 p+thinSpatialPoint 0 q := by
        ext i
        exact Fin.cases (by simp [thinSpatialPoint]) (fun _ => rfl) i
      rw [eq,diracSlash_add]
    map_smul' := fun t q => by
      have eq : thinSpatialPoint 0 (t • q) = t • thinSpatialPoint 0 q := by
        ext i
        exact Fin.cases (by simp [thinSpatialPoint]) (fun _ => rfl) i
      rw [eq,diracSlash_real_smul]
      ext i j
      exact Complex.real_smul.symm }

private def widthScale {τ : ℝ} (hτ : 0<τ) : Three ≃L[ℝ] Three :=
  (LinearEquiv.smulOfUnit (M:=Three) (Units.mk0 (sqrt τ) (sqrt_pos.mpr hτ).ne')).toContinuousLinearEquiv

def hoppingSymbol {τ : ℝ} (hτ : 0<τ) : 𝓢(Three,DiracMatrix) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) spatialAlpha.hasTemperateGrowth
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (widthScale hτ) UV.GaussianSymbol.gaussian)

theorem hopping_symbol_value {τ : ℝ} (hτ : 0<τ) (q : Three) :
    hoppingSymbol hτ q = spatialAlpha (exp (-(τ*‖q‖^2)) • q) := by
  change exp (-‖sqrt τ • q‖^2) • spatialAlpha q = _
  rw [map_smul,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hτ.le]

private theorem symbol_first {τ : ℝ} (hτ : 0<τ) (u : UnitVector Three) (q : Three) :
    fderiv ℝ (hoppingSymbol hτ) q u.val = spatialAlpha (mark τ u q) := by
  let f := hoppingSymbol hτ
  let y := fun s : ℝ => q+s • u.val
  have line : HasDerivAt y u.val 0 := by simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const u.val).const_add q
  have h := ((f.smooth (n:=1)).differentiable le_rfl (y 0)).hasFDerivAt.comp_hasDerivAt 0 line
  have d := spatialAlpha.hasFDerivAt.comp_hasDerivAt 0 (mark_derivative τ u q)
  have val : f ∘ y = spatialAlpha ∘ fun s : ℝ => exp (-(τ*‖q+s • u.val‖^2)) • (q+s • u.val) :=
    funext (fun t => hopping_symbol_value hτ (y t))
  change HasDerivAt (f ∘ y) _ 0 at h
  rw [val] at h
  simpa only [y,zero_smul,add_zero] using h.unique d

/-- The actual displacement-space kernel of the first Wilson exponential
variation integrates to the marked spinor symbol at each radius. -/
theorem optical_wilson_link {τ : ℝ} (hτ : 0<τ) (u : UnitVector Three) (P k : Three) :
    let K := gradedFourierWilsonKernel (hoppingSymbol hτ) (fun _ : Fin 1 => u) 0 (fun _ => P) k
    Integrable K ∧ (∫ z,K z) = ∫ s,spatialAlpha (mark τ u (k+s • P)) ∂chord := by
  intro K
  have raw := graded_fourier_wilson_contact (hoppingSymbol hτ) (fun _ : Fin 1 => u) 0 (fun _ => P) k
  refine ⟨raw.1,raw.2.trans ?_⟩
  let I := (volume : Measure ℝ).restrict (Icc 0 1)
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have mp := measurePreserving_piUnique (fun _ : Fin 1 => I)
  have unitLaw : I=chord := Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [←unitLaw]
  have changevar := mp.integral_comp e.measurableEmbedding (fun s => spatialAlpha (mark τ u (k+s • P)))
  change (∫ s,iteratedFDeriv ℝ 1 (hoppingSymbol hτ) _ _ ∂twoBandPathFractions 1) = _
  simp only [Fin.sum_univ_one,zero_add,iteratedFDeriv_one_apply,symbol_first hτ]
  exact changevar

/-- The ordinary matrix obtained by varying the link in displacement
space and averaging over both radial ground preparations is exactly the
spatial Dirac matrix used in the two-band trace. -/
theorem measured_wilson_current (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a τ : ℝ→ℝ} (ha : Measurable a) (hτ : Measurable τ) (apos : ∀ r,0≤a r) (tp : ∀ r,0<τ r)
    (v : ℝ) (u : UnitVector Three) (P k : Three) :
    (∫ r,(v*exp (-(a r*‖P‖))) • (∫ z,gradedFourierWilsonKernel (hoppingSymbol (tp r))
      (fun _ : Fin 1 => u) 0 (fun _ => P) k z) ∂μ) = spatialAlpha (projected μ a τ v u P k) := by
  let G := fun z : ℝ×ℝ => (v*exp (-(a z.1*‖P‖))) • mark (τ z.1) u (k+z.2 • P)
  have hi : Integrable G (μ.prod chord) := by
    apply (integrable_const (|v| * 3)).mono' (show Measurable G by dsimp [G,mark]; fun_prop).aestronglyMeasurable
    filter_upwards with z
    dsimp only [G]
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    have e := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (apos z.1) (norm_nonneg P)))
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) e) (mark_bound (tp _).le _ _) (norm_nonneg _) (abs_nonneg _)
  rw [show spatialAlpha (projected μ a τ v u P k)=∫ z,spatialAlpha (G z) ∂(μ.prod chord) from
    (spatialAlpha.integral_comp_comm hi).symm,integral_prod _ (spatialAlpha.integrable_comp hi)]
  apply integral_congr_ae
  filter_upwards with r
  rw [(optical_wilson_link (tp r) u P k).2,←integral_smul]
  apply integral_congr_ae
  exact .of_forall fun s => (map_smul spatialAlpha _ _).symm



/-- The band weights in the spectral test are the opposite-band trace of
the same first variation of the physical Wilson link at both ports. The
sign of the velocity is immaterial to this positive transition. -/
theorem measured_optical_band {κ v L : ℝ} (hκ : 0<κ) (hv : v≠0) (hL : 0<L)
    (m : ℝ) (ell : ℤ) (energy : ℤ→ℝ) {χ : ℝ→ℝ} (hχ : Measurable χ)
    (positive : ∀ r∈Ioo (0:ℝ) 1,0<χ r) (normχ : Integrable (fun r => r^4*χ r^2) interior)
    (u : UnitVector Three) (P : Three) (trans : inner ℝ P u.val=0) :
    let E := 2*m+energy ell-energy 0
    let μ := radialOverlap neutralProfile χ
    let τ := calibratedWidth κ
    let J := fun k => ∫ r,(v*exp (-(sqrt (τ r)*‖P‖))) •
      (∫ z,gradedFourierWilsonKernel (hoppingSymbol (width_pos hκ r))
        (fun _ : Fin 1 => u) 0 (fun _ => P) k z) ∂μ
    let B := UV.FurtherOptical.projector UV.FurtherOptical.massAxis
    let W := fun k => ((B*J k*(1-B)*J k).trace).re
    let box := fun n => W (orderedTorusMomentum (fun _ => 2*π/L) n)
    let A := (∫ k,W k)/(2*π)^3
    let ρ := ENNReal.ofReal A • Measure.dirac E
    Integrable W ∧ Summable box ∧ 0<(∑' n,box n)/L^3 ∧ 0<A ∧ 0<ρ {E} ∧
      (E<‖P‖ → 0<ρ (Iio ‖P‖)) ∧ (∀ t : ℝ,(∫ y,exp (-t*y) ∂ρ)=A*exp (-t*E)) := by
  intro E μ τ J B W box A ρ
  obtain ⟨hφ,hp,⟨C,hc⟩,_,_⟩ := neutral_profile_normalized
  obtain ⟨fin,_,_⟩ := calibrated_overlap hφ hχ (fun r hr => ⟨hp r hr,positive r hr⟩) hc normχ hκ
  letI : IsFiniteMeasure μ := fin
  let a := fun r => sqrt (τ r)
  have ht := width_measurable κ
  have ha : Measurable a := continuous_sqrt.measurable.comp ht
  have eqW (k : Three) : W k = transitionSquare (projected μ a τ v u P k) := by
    have e : J k=spatialAlpha (projected μ a τ v u P k) :=
      measured_wilson_current μ ha ht (fun _ => sqrt_nonneg _) (width_pos hκ) v u P k
    dsimp only [W]
    rw [e]
    rfl
  have same := funext eqW
  dsimp only [box,A,ρ]
  rw [same]
  exact calibrated_angular_band hκ hv hL m ell energy hχ positive normχ u P trans

end UV.OpticalCurrentCone

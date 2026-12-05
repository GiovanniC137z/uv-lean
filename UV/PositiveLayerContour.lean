import UV.ContinueSpectrumForms
import UV.SpectralContourFubini
import UV.NextShellMultiplier

/-! Contour boundary values of the actual boundary/layer spectrum. The
large-spectral-mass estimates use only the integrable Stieltjes weight.
This allows layers whose unweighted spectral mass is infinite. -/

noncomputable section
open MeasureTheory Filter Set UV.Carrier
open scoped Topology NNReal

namespace UV.SectorPlane

private def contourPart : Bool → ℝ → ℝ → ℝ
  | true => polePoisson
  | false => polePV

private def partTest (c : Bool) (h : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ w : ℝ, contourPart c h (w - s) * f w

private theorem part_translate (c : Bool) (h : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    partTest c h f s = ∫ D : ℝ, contourPart c h D * f (D + s) := by
  simpa only [partTest, add_sub_cancel_right] using
    (integral_add_right_eq_self (fun w : ℝ => contourPart c h (w-s) * f w) s).symm

private def partBoundary (c : Bool) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if c then Real.pi * f s else ∫ D in Ioi (0:ℝ), symmetricTest (fun D => f (D+s)) D

private theorem part_limit (c : Bool) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hs : HasCompactSupport f) (s : ℝ) :
    Tendsto (fun h => partTest c h f s) (𝓝[>] (0:ℝ)) (𝓝 (partBoundary c f s)) := by
  have hL : LipschitzWith L (fun D => f (D+s)) := by
    simpa using hf.comp (isometry_add_right s).lipschitz
  have hi := (measurePreserving_add_right volume s).integrable_comp_of_integrable
    (hf.continuous.integrable_of_hasCompactSupport hs)
  obtain ⟨C,hC⟩ := hf.continuous.bounded_above_of_compact_support hs
  cases c
  · simpa only [part_translate, contourPart, partBoundary, Bool.false_eq_true, if_false] using
      pole_pv_test_limit hL hi
  · simpa only [part_translate, contourPart, partBoundary, if_true, zero_add] using
      pole_poisson_test_limit hL.continuous C (fun D => hC (D+s))

private theorem poisson_translated_bound {h : ℝ} (hh : 0<h) {f : ℝ → ℝ} (C : ℝ)
    (hC : ∀ w, ‖f w‖ ≤ C) (s : ℝ) : ‖partTest true h f s‖ ≤ Real.pi * C := by
  rw [part_translate]
  have hb := norm_integral_le_of_norm_le
    ((opposite_shell_kernel_integrable hh).const_mul (C*h))
    (f := fun D => polePoisson h D * f (D+s))
    (Eventually.of_forall fun D => by
      rw [norm_mul,Real.norm_of_nonneg (pole_poisson_nonneg hh.le D)]
      exact (mul_le_mul_of_nonneg_left (hC (D+s)) (pole_poisson_nonneg hh.le D)).trans_eq
        (by unfold polePoisson oppositeShellKernel; ring))
  rw [integral_const_mul,opposite_shell_kernel_mass hh] at hb
  exact hb.trans_eq (by field_simp)

private theorem part_off_bound (c : Bool) {h D : ℝ} (hh : 0<h) (hD : D ≠ 0) :
    ‖contourPart c h D‖ ≤ 1/|D| := by
  have hden : 0 < D^2 + h^2 := by positivity
  have ha := abs_pos.mpr hD
  cases c
  · rw [contourPart,polePV,Real.norm_eq_abs,abs_div,abs_of_pos hden,
      div_le_div_iff₀ hden ha,← sq,sq_abs,one_mul]
    linarith [sq_nonneg h]
  · rw [contourPart,polePoisson,Real.norm_eq_abs,abs_div,abs_of_pos hden,
      abs_of_pos hh,div_le_div_iff₀ hden ha,one_mul]
    nlinarith [sq_nonneg (h-|D|),sq_abs D,sq_nonneg h,sq_nonneg D]

/-- Uniform in pole height, with the reciprocal decay required by the
actual layer/pair Stieltjes measure on its positive spectral support. -/
private theorem part_weight_bound (c : Bool) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hs : HasCompactSupport f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, ∀ h > 0,
      ‖partTest c h f s‖ ≤ C / (1+s) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (continuousOn_id (α := ℝ))
  let R := max B 1
  have hR : 1 ≤ R := le_max_right _ _
  have hzero (w : ℝ) (hw : R < |w|) : f w = 0 := by
    by_contra h
    exact hw.not_ge ((hB w (subset_tsupport f h)).trans (le_max_left _ _))
  obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hs
  have hM₀ := (norm_nonneg _).trans (hM 0)
  let N := 2*(L:ℝ)*(3*R+2) + Real.pi*M
  let J := ∫ w, ‖f w‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨(2*R+2)*N + 2*J, by positivity, ?_⟩
  intro s hs₀ h hh
  have hsp : 0 < 1+s := by linarith
  by_cases hnear : s ≤ 2*R+1
  · have hn : ‖partTest c h f s‖ ≤ N := by
      cases c
      · rw [part_translate]
        have hL : LipschitzWith L (fun D => f (D+s)) := by
          simpa using hf.comp (isometry_add_right s).lipschitz
        have h := compact_shell_pv_norm_bound hL (r := 3*R+2) (by linarith) hh
          (fun D hD => hzero _ (by
            have htri := abs_sub (D+s) s
            rw [add_sub_cancel_right,abs_of_nonneg hs₀] at htri
            linarith))
        exact h.trans (le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le hM₀))
      · exact (poisson_translated_bound hh M hM s).trans
          (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ hsp]
    calc
      _ ≤ N*(1+s) := mul_le_mul_of_nonneg_right hn hsp.le
      _ ≤ (2*R+2)*N + 2*J := by nlinarith [mul_nonneg (sub_nonneg.mpr hnear) hN]
  · have hc : 0 ≤ 2/(1+s) := by positivity
    have ht := norm_integral_le_of_norm_le (μ := volume) (f := fun w : ℝ => contourPart c h (w-s) * f w)
      ((hf.continuous.integrable_of_hasCompactSupport hs).norm.const_mul (2/(1+s)))
      (Eventually.of_forall fun w => by
        by_cases hw : f w = 0
        · simp [hw]
        have hw' : |w| ≤ R := le_of_not_gt fun h => hw (hzero w h)
        have hgap : w < s := by linarith [le_abs_self w]
        have hdist : 1/|w-s| ≤ 2/(1+s) := by
          rw [abs_of_neg (sub_neg.mpr hgap),div_le_div_iff₀ (by linarith) hsp]
          linarith [le_abs_self w]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((part_off_bound c hh (sub_ne_zero.mpr hgap.ne)).trans hdist) (norm_nonneg _))
    rw [integral_const_mul] at ht
    exact ht.trans (by change 2/(1+s)*J ≤ _; rw [le_div_iff₀ hsp]; field_simp; nlinarith [mul_nonneg (by linarith : 0 ≤ 2*R+2) hN])

private theorem part_measurable (c : Bool) (h : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (partTest c h f) := by
  have hk : Measurable (contourPart c h) := by cases c <;> unfold contourPart polePV polePoisson <;> fun_prop
  exact (((hk.comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

private theorem weighted_part_limit (c : Bool) (ν : Measure ℝ) (A : ℝ → ℝ) (hA : Measurable A)
    (hpos : ∀ᵐ s ∂ν, 0 ≤ s) (hweight : Integrable (fun s => A s /(1+s)) ν)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hs : HasCompactSupport f) :
    Tendsto (fun h => ∫ s, A s * partTest c h f s ∂ν) (𝓝[>] (0:ℝ))
      (𝓝 (∫ s, A s * partBoundary c f s ∂ν)) := by
  obtain ⟨C,hC,hb⟩ := part_weight_bound c hf hs
  apply tendsto_integral_filter_of_dominated_convergence (fun s => C*‖A s/(1+s)‖)
    (Eventually.of_forall fun h => (hA.mul (part_measurable c h hf.continuous.measurable)).aestronglyMeasurable)
    _ (hweight.norm.const_mul C) (Eventually.of_forall fun s => (part_limit c hf hs s).const_mul (A s))
  filter_upwards [self_mem_nhdsWithin] with h hh
  filter_upwards [hpos] with s hpos
  rw [norm_mul,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 1+s)]
  exact (mul_le_mul_of_nonneg_left (hb s hpos h hh) (norm_nonneg _)).trans_eq (by ring)

private theorem weighted_part_integrable (c : Bool) (ν : Measure ℝ) (A : ℝ → ℝ) (hA : Measurable A)
    (hpos : ∀ᵐ s ∂ν, 0 ≤ s) (hweight : Integrable (fun s => A s /(1+s)) ν)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hs : HasCompactSupport f) (h : Height) :
    Integrable (fun s => A s * partTest c h f s) ν := by
  obtain ⟨C,hC,hb⟩ := part_weight_bound c hf hs
  apply (hweight.norm.const_mul C).mono'
    (hA.mul (part_measurable c h hf.continuous.measurable)).aestronglyMeasurable
  filter_upwards [hpos] with s hpos
  rw [norm_mul,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 1+s)]
  exact (mul_le_mul_of_nonneg_left (hb s hpos h h.property) (norm_nonneg _)).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E]

private theorem Plane.spectral_test_parts (d : Plane E) (ε : Evolution) (h : Height)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (s : ℝ) :
    (∫ w, (f w : ℂ) * d.spectralContourCoefficient ε h (w-s)) =
      (partTest true h f s : ℂ) + ((d.eta ε : ℂ) * Complex.I) * (partTest false h f s : ℂ) := by
  have hi (c : Bool) : Integrable (fun w : ℝ => contourPart c h (w-s) * f w) := by
    have hden : ∀ w : ℝ, (w-s)^2 + (h:ℝ)^2 ≠ 0 := fun _ => (by have hh:=h.property; positivity)
    have hc : Continuous (fun w => contourPart c h (w-s)) := by
      cases c
      · exact (continuous_id.sub continuous_const).div (by fun_prop) hden
      · exact continuous_const.div (by fun_prop) hden
    exact (hc.mul hf).integrable_of_hasCompactSupport (hs.mul_left (f := _))
  unfold partTest
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (hi true).ofReal ((hi false).ofReal.const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  rw [Plane.spectralContourCoefficient, d.pole_coefficient_split]
  simp only [contourPart, Complex.ofReal_mul]
  have hη : (d.eta ε : ℂ)^2 = 1 := by exact_mod_cast d.eta_sq ε
  linear_combination -(f w : ℂ) * (polePoisson h (w-s) : ℂ) *
    (((d.eta ε : ℂ)^2)*Complex.I_sq - hη)

private theorem Plane.spectral_pair_parts (d : Plane E) (ε : Evolution) (h : Height)
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → ℝ) (hA : Measurable A)
    (hpos : ∀ᵐ s ∂ν, 0 ≤ s) (hw : Integrable (fun s => A s/(1+s)) ν)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hs : HasCompactSupport f) :
    d.spectralContourPair ε h ν A f = directed (((∫ s,A s * partTest true h f s ∂ν : ℝ) : ℂ) +
      ((d.eta ε : ℂ)*Complex.I) * ((∫ s,A s * partTest false h f s ∂ν : ℝ) : ℂ)) := by
  rw [d.spectral_contour_fubini ε h ν A hA hpos hw hf.continuous hs]
  apply congrArg directed
  have hi := fun c => weighted_part_integrable c ν A hA hpos hw hf hs h
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (hi true).ofReal ((hi false).ofReal.const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [d.spectral_test_parts ε h hf.continuous hs s]
  push_cast
  ring

/-- The symmetric principal-value test of the full pair entry on the
common spectral law; the variable of integration D is the displacement w−s. -/
def spectralEntryPV (ν : Measure ℝ) (A f : ℝ → ℝ) : ℝ :=
  ∫ s, A s * (∫ D in Ioi (0:ℝ), symmetricTest (fun D => f (D+s)) D) ∂ν

/-- Each contour ordering has its own boundary under just the absolute
Stieltjes weight and nonnegative mass support. Both carrier characters
are retained in the result. -/
theorem Plane.stieltjes_contour_boundary (d : Plane E) (α : Evolution) (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → ℝ) (hA : Measurable A) (hpos : ∀ᵐ s ∂ν, 0 ≤ s)
    (hw : Integrable (fun s => A s/(1+s)) ν) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hs : HasCompactSupport f) :
    Tendsto (fun h : Height => d.spectralContourPair (d.s.contourBranch α) h ν A f)
      poleBoundaryHeights (𝓝 (directed (((Real.pi * ∫ s,A s*f s ∂ν : ℝ) : ℂ) +
        ((evolutionSign α : ℂ)*Complex.I) * (spectralEntryPV ν A f : ℂ)))) := by
  have hpart (c : Bool) := (weighted_part_limit c ν A hA hpos hw hf hs).comp
    (tendsto_comap : Tendsto (fun h : Height => (h:ℝ)) poleBoundaryHeights (𝓝[>] (0:ℝ)))
  have heq : (∫ s,A s * partBoundary true f s ∂ν) = Real.pi * ∫ s,A s*f s ∂ν := by
    simp only [partBoundary, if_true, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by dsimp only; ring
  have H := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hpart true)).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hpart false)).const_mul
      ((evolutionSign α : ℂ) * Complex.I))
  rw [heq] at H
  apply (directed_shell_readout_continuous.continuousAt.tendsto.comp H).congr
  intro h
  rw [d.spectral_pair_parts _ h ν A hA hpos hw hf hs, d.contour_branch_side]
  rfl

/-- The fixed-copy sampled-layer entry, with atom and continuum carried
by the same measure. The amplitudes identify the row and column. -/
def layerSpectralEntry (β b M₂ r r' s : ℝ) : ℝ :=
  RevisionSpectrum.continueLayerMultiplier β b M₂ r s *
    RevisionSpectrum.continueLayerMultiplier β b M₂ r' s

open RevisionSpectrum in
/-- Observable weight common to the two orderings, written explicitly as
the isolated bound mode plus the continuum of the sampled-layer action. -/
theorem positive_layer_contour_source {β b M₂ : ℝ} (hβ : 0<β) (hb : b<M₂) (r r' : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ s,layerSpectralEntry β b M₂ r r' s * f s ∂resumeBulkBoundaryMeasure β b M₂) =
    bulkResidue β b M₂ * Real.exp (-r*bulkKappa β b M₂) * Real.exp (-r'*bulkKappa β b M₂) *
      f (bulkPole β b M₂) + ∫ s : ℝ in Ioi M₂, continueLayerDensity β b M₂ r r' s * f s := by
  letI := resumeBulkBoundaryMeasure_probability hβ hb
  have hA := (continueLayerMultiplier_continuous β b M₂ r).mul (continueLayerMultiplier_continuous β b M₂ r')
  have hi : Integrable (fun s => layerSpectralEntry β b M₂ r r' s * f s) (resumeBulkBoundaryMeasure β b M₂) :=
    (hA.mul hf).integrable_of_hasCompactSupport hs.mul_left
  unfold resumeBulkBoundaryMeasure at hi ⊢
  obtain ⟨ha,hc⟩ := integrable_add_measure.mp hi
  rw [integral_add_measure ha hc, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (bulkResidue_positive hβ hb).le,
    integral_withDensity_eq_integral_toReal_smul (by unfold bulkBoundaryDensity; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (∫ s in Ioi M₂, (ENNReal.ofReal (bulkBoundaryDensity β (Real.sqrt (s-M₂)) (b-s))).toReal •
          (layerSpectralEntry β b M₂ r r' s * f s)) =
      ∫ s in Ioi M₂, continueLayerDensity β b M₂ r r' s * f s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [ENNReal.toReal_ofReal (by unfold bulkBoundaryDensity; positivity), smul_eq_mul,
      layerSpectralEntry, continueLayerMultiplier_on_continuum hβ hs, continueLayerMultiplier_on_continuum hβ hs]
    unfold continueLayerDensity
    ring
  rw [heq, layerSpectralEntry, continueLayerMultiplier_at_atom hβ hb, continueLayerMultiplier_at_atom hβ hb,
    smul_eq_mul]
  ring

/-- Both tested orderings and their sum for any two sampled layers. The
gap root and the normal continuum are those of the original action. -/
theorem Plane.positive_layer_contour_orderers (d : Plane E) {β b M₂ r r' : ℝ}
    (hβ : 0<β) (hb₀ : 0<b) (hb : b<M₂) (hr : 0≤r) (hr' : 0≤r')
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hs : HasCompactSupport f) :
    let ν := RevisionSpectrum.resumeBulkBoundaryMeasure β b M₂
    let A := layerSpectralEntry β b M₂ r r'
    let G := fun α (h : Height) => d.spectralContourPair (d.s.contourBranch α) h ν A f
    (∀ α : Evolution, Tendsto (G α) poleBoundaryHeights (𝓝 (directed
      (((Real.pi * ∫ s,A s*f s ∂ν : ℝ) : ℂ) +
        ((evolutionSign α : ℂ)*Complex.I) * (spectralEntryPV ν A f : ℂ))))) ∧
    Tendsto (fun h => G .ascending h + G .descending h) poleBoundaryHeights
      (𝓝 (directed (((2 * Real.pi * ∫ s,A s*f s ∂ν : ℝ) : ℂ)))) := by
  intro ν A G
  letI : IsProbabilityMeasure ν := RevisionSpectrum.resumeBulkBoundaryMeasure_probability hβ hb
  have sides := fun α => d.stieltjes_contour_boundary α ν A
    (((RevisionSpectrum.continueLayerMultiplier_continuous _ _ _ _).mul
      (RevisionSpectrum.continueLayerMultiplier_continuous _ _ _ _)).measurable)
    (RevisionSpectrum.resumeBulkBoundaryMeasure_nonnegative_support hβ hb₀ hb)
    (RevisionSpectrum.continue_layer_pair_measure hβ hb₀ hb (x := 1) zero_lt_one hr hr').1 hf hs
  refine ⟨sides,?_⟩
  have H := (sides .ascending).add (sides .descending)
  convert H using 2
  apply quotientCharacterEquiv.injective
  simp [directed,evolutionSign]
  constructor <;> ring

end UV.SectorPlane

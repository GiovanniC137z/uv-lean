import UV.InvariantMassBorn
import UV.ContinuationPoleBoundary
import Mathlib.Tactic

/-! Internal squared-mass resolvent. The convolution below retains the
entire channel law. It does not prescribe a pole for a carrier line. -/
noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology NNReal
namespace UV.InvariantMass

variable (P : Measure Channels) [IsProbabilityMeasure P] (J : RestChart) (m : ℝ)
    {f : ℝ → ℝ} {L : ℝ≥0}

def shellTest (f : ℝ → ℝ) (d : ℝ) := ∫ x, f (massSq J m x - d) ∂P

private theorem shifted_int (hf : LipschitzWith L f) (hi : Integrable f) :
    Integrable (fun p : Channels × ℝ => f (massSq J m p.1 - p.2)) (P.prod volume) := by
  have hm := hf.continuous.measurable.comp
    (((mass_measurable J m).comp measurable_fst).sub measurable_snd)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun x => (volume.measurePreserving_sub_left (massSq J m x)).integrable_comp hi.aestronglyMeasurable |>.mpr hi
  · apply (integrable_const (μ:=P) (∫ s, ‖f s‖)).congr
    exact ae_of_all _ fun x => (integral_sub_left_eq_self (fun s => ‖f s‖) volume (massSq J m x)).symm

private theorem slice_int (hf : LipschitzWith L f) {C : ℝ} (hc : ∀ s, ‖f s‖ ≤ C) (d : ℝ) :
    Integrable (fun x => f (massSq J m x - d)) P :=
  Integrable.of_bound (hf.continuous.measurable.comp
    ((mass_measurable J m).sub_const d)).aestronglyMeasurable C (ae_of_all _ fun _ => hc _)

theorem shellTest_lipschitz (hf : LipschitzWith L f) {C : ℝ} (hc : ∀ s, ‖f s‖ ≤ C) :
    LipschitzWith L (shellTest P J m f) := by
  apply LipschitzWith.of_dist_le_mul
  intro d e
  rw [dist_eq_norm,shellTest,shellTest,←integral_sub (slice_int P J m hf hc d)
    (slice_int P J m hf hc e)]
  have h := norm_integral_le_of_norm_le_const (μ:=P) (C:= (L:ℝ) * dist d e)
    (f:=fun x => f (massSq J m x - d) - f (massSq J m x - e)) (ae_of_all _ fun x => by
      rw [←dist_eq_norm]
      simpa only [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm e d] using hf.dist_le_mul (massSq J m x - d) (massSq J m x - e))
  simpa using h

theorem shell_exchange (hf : LipschitzWith L f) (hi : Integrable f)
    (K : ℝ → ℝ) (hk : Measurable K) {M : ℝ} (hb : ∀ d, ‖K d‖ ≤ M) :
    (∫ s, (∫ x, K (massSq J m x - s) ∂P) * f s) =
      ∫ d, K d * shellTest P J m f d := by
  have h₁ : Integrable (fun p : Channels × ℝ => K (massSq J m p.1 - p.2) * f p.2)
      (P.prod volume) := hi.comp_snd P |>.bdd_mul'
    (hk.comp (((mass_measurable J m).comp measurable_fst).sub measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun _ => hb _)
  have h₂ := (shifted_int P J m hf hi).bdd_mul' (hk.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun _ => hb _)
  simp only [shellTest,← integral_mul_const,← integral_const_mul]
  rw [←integral_integral_swap (f:=fun x s => K (massSq J m x - s) * f s) h₁,
      ←integral_integral_swap (f:=fun x d => K d * f (massSq J m x - d)) h₂]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun d => K d * f (massSq J m x - d)) volume (massSq J m x)

def upperCompression (s ε : ℝ) := ∫ x, freeFactor J m (s + ε * Complex.I) x ∂P

private theorem components (s ε : ℝ) (x : Channels) :
    let z := freeFactor J m (s + ε * Complex.I) x
    z.re = polePV ε (massSq J m x - s) ∧ z.im = polePoisson ε (massSq J m x - s) := by
  simp [freeFactor,Complex.inv_re,Complex.inv_im,Complex.normSq_apply,polePV,polePoisson,sq]

theorem shell_boundary (hf : LipschitzWith L f) (hi : Integrable f)
    {C : ℝ} (hc : ∀ s, ‖f s‖ ≤ C) :
    Tendsto (fun ε => ∫ s, (upperCompression P J m s ε).re * f s) (𝓝[>] 0)
      (𝓝 (∫ d in Ioi 0, symmetricTest (shellTest P J m f) d)) ∧
    Tendsto (fun ε => ∫ s, (upperCompression P J m s ε).im * f s) (𝓝[>] 0)
      (𝓝 (Real.pi * ∫ x, f (massSq J m x) ∂P)) := by
  have h := shellTest_lipschitz P J m hf hc
  have bound (d) : ‖shellTest P J m f d‖ ≤ C := by
    simpa [shellTest] using norm_integral_le_of_norm_le_const (μ:=P)
      (f:=fun x => f (massSq J m x - d)) (C:=C) (ae_of_all _ fun x => hc _)
  have int (s ε : ℝ) (he : 0<ε) :
      Integrable (freeFactor J m (s + ε * Complex.I)) P :=
    Integrable.of_bound (factor_measurable _ _ _).aestronglyMeasurable _
      (ae_of_all _ (factor_off_real J m (z:=s + ε * Complex.I) (by simpa using he.ne')))
  constructor
  · apply (pole_pv_test_limit h (shifted_int P J m hf hi).integral_prod_right).congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    have hp : 0<ε := he
    have b (d : ℝ) : ‖polePV ε d‖ ≤ ε⁻¹ := by
      rw [polePV,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0<d^2+ε^2),
        div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ hp]
      nlinarith [sq_nonneg (|d|-ε),sq_abs d]
    rw [←shell_exchange P J m hf hi _ (by unfold polePV; fun_prop) b]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    dsimp only
    have heq := integral_re (int s ε hp)
    change _ = (upperCompression P J m s ε).re at heq
    rw [←heq]
    simp_rw [show ∀ x, RCLike.re (freeFactor J m (s + ε * Complex.I) x) =
      polePV ε (massSq J m x - s) from fun x => (components J m s ε x).1]
  · have l := pole_poisson_test_limit h.continuous C bound
    rw [show shellTest P J m f 0 = _ from (by simp [shellTest] :
      shellTest P J m f 0 = ∫ x, f (massSq J m x) ∂P)] at l
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    have hp : 0<ε := he
    have b (d : ℝ) : ‖polePoisson ε d‖ ≤ ε⁻¹ := by
      rw [polePoisson,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),
        ←div_eq_inv_mul,le_div_iff₀ hp]
      nlinarith [sq_nonneg d]
    rw [←shell_exchange P J m hf hi _ (by unfold polePoisson; fun_prop) b]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    dsimp only
    have heq := integral_im (int s ε hp)
    change _ = (upperCompression P J m s ε).im at heq
    rw [←heq]
    simp_rw [show ∀ x, RCLike.im (freeFactor J m (s + ε * Complex.I) x) =
      polePoisson ε (massSq J m x - s) from fun x => (components J m s ε x).2]

/-- On the normalized channel law, a strictly positive test detects a
nonzero spectral distribution, without any density assumption. -/
theorem prepared_shell_weight {a : ℝ} (ha : 0<a) {c : ℕ → ℂ}
    (hn : HasSum (fun n => ‖c n‖^2) 1) (hf : LipschitzWith L f) (hi : Integrable f)
    {C : ℝ} (hc : ∀ s, ‖f s‖ ≤ C) (hp : ∀ s, 0 < f s) :
    ∃ w : ℝ, 0 < w ∧ Tendsto
      (fun ε => ∫ s, (upperCompression (channelLaw a c) J m s ε).im * f s)
      (𝓝[>] 0) (𝓝 w) := by
  letI := channels_normalized ha hn
  refine ⟨_,?_,(shell_boundary (channelLaw a c) J m hf hi hc).2⟩
  apply mul_pos Real.pi_pos
  have h : Integrable (fun x => f (massSq J m x)) (channelLaw a c) := by
    simpa using slice_int (channelLaw a c) J m hf hc 0
  rw [integral_pos_iff_support_of_nonneg (fun _ => (hp _).le) h]
  simp [Function.support, (hp _).ne']

end UV.InvariantMass

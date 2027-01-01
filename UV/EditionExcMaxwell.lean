import UV.EditionExcResponse
import UV.ContinueNormalPhotonEnvelope

/-! Two independent transverse polarizations. Condition on the longitudinal
and clock coordinates. Only a unit phase is used for each conditional
second moment, so no finite variation of the Brownian line is required. -/
noncomputable section
namespace UV.ExcMaxwell
open MeasureTheory Set Real UV.SectorPlane UV.ExcPinned UV.SlabPhoton
open scoped ENNReal

variable {I : Type} (B : HilbertBasis I ℝ Space)

theorem single {T : ℝ} (hT : 0<T) (θ : ℝ → ℝ) (ht : Measurable θ) :
    (∫ z, ‖current B T θ ht z‖^2 ∂white I) ≤ 2*T := by
  rw [current_width B hT]
  have hc : Integrable (fun t => cos (θ t)) tm := fin (measurable_cos.comp ht) (fun _ => abs_cos_le_one _)
  have hs : Integrable (fun t => sin (θ t)) tm := fin (measurable_sin.comp ht) (fun _ => abs_sin_le_one _)
  apply mul_le_of_le_one_right (by positivity)
  apply sub_le_self
  have e (u : ℝ) : (∫ v, cos (θ u - θ v) ∂tm) =
      cos (θ u) * (∫ v, cos (θ v) ∂tm) + sin (θ u) * (∫ v, sin (θ v) ∂tm) := by
    simp_rw [cos_sub]
    rw [integral_add (hc.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul]
  simp_rw [e]
  rw [integral_add (hc.mul_const _) (hs.mul_const _),integral_mul_const,integral_mul_const]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

def photons (πk : Measure Spatial) := πk.prod (volume : Measure ℝ)
def density (h : Spatial → ℂ) (q : Spatial × ℝ) :=
  ‖h q.1‖^2 * (‖q.1‖^2 + q.2^2)⁻¹ / (2*π)

theorem slice (πk : Measure Spatial) (hp : ∀ᵐ k ∂πk, k ≠ 0)
    (h : Spatial → ℂ) (hm : Measurable h) :
    (∫⁻ q, ENNReal.ofReal (density h q) ∂photons πk) =
    ∫⁻ k, ENNReal.ofReal (‖h k‖^2 / (2*‖k‖)) ∂πk := by
  unfold photons
  rw [lintegral_prod _ (by unfold density; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hp] with k hk
  have hv := norm_pos_iff.mpr hk
  have hi : Integrable (fun ω : ℝ => (‖k‖^2+ω^2)⁻¹) := by
    by_contra hn
    have eq := normal_rank_three_maxwell_slice k hk
    rw [integral_undef hn] at eq
    exact (by positivity : 0 < π/‖k‖).ne eq
  unfold density
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi.const_mul _).div_const _)
      (ae_of_all _ fun _ => by dsimp; positivity),integral_div,integral_const_mul,
    normal_rank_three_maxwell_slice _ hk]
  congr 1
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The phase may depend on the clock and longitudinal coordinates
through any measurable angle, including the translation phase. -/
theorem fluctuations {T : ℝ} (hT : 0<T) (πk : Measure Spatial)
    (hp : ∀ᵐ k ∂πk, k ≠ 0) (h : Spatial → ℂ) (hm : Measurable h)
    (J : Ω → Spatial × ℝ → ℝ)
    (θ : Ω → Spatial × ℝ → ℝ → ℝ) (ht : ∀ w q, Measurable (θ w q))
    (hc : ∀ w q, J w q =
      (∫ z, ‖current B T (θ w q) (ht w q) z‖^2 ∂white I) +
      (∫ z, ‖current B T (θ w q) (ht w q) z‖^2 ∂white I)) :
    (∫⁻ w, ∫⁻ q, ENNReal.ofReal (density h q * J w q) ∂photons πk ∂μ) ≤
    ENNReal.ofReal (4*T) * ∫⁻ k, ENNReal.ofReal (‖h k‖^2 / (2*‖k‖)) ∂πk := by
  rw [←slice πk hp h hm,←lintegral_const_mul _ (by unfold density; fun_prop)]
  rw [←show (∫⁻ _w, ∫⁻ q, ENNReal.ofReal (4*T) * ENNReal.ofReal (density h q) ∂photons πk ∂μ) = (∫⁻ q, ENNReal.ofReal (4*T) * ENNReal.ofReal (density h q) ∂photons πk) by simp]
  apply lintegral_mono
  intro w
  apply lintegral_mono
  intro q
  dsimp only
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 ≤ density h q := by unfold density; positivity
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by rw [hc];linarith [single B hT (θ w q) (ht w q)]) hd

/-- Return from the one-mode conditional representation to the actual
squared norm integral. The two transverse copies have the same second
moment even though the frames used for conditioning depend on q. -/
theorem mean_square {T : ℝ} (hT : 0<T) (πk : Measure Spatial) [SFinite πk]
    (hp : ∀ᵐ k ∂πk, k ≠ 0) (h : Spatial → ℂ) (hm : Measurable h)
    {Γ : Type*} [MeasurableSpace Γ] (ρ : Measure Γ) [IsProbabilityMeasure ρ]
    (J : Ω → Spatial × ℝ → ℝ) (hj : Measurable (Function.uncurry J))
    (θ : Γ → Spatial × ℝ → ℝ → ℝ) (ht : ∀ w q, Measurable (θ w q))
    (hc : ∀ q, (∫⁻ w, ENNReal.ofReal (J w q) ∂μ) =
      ∫⁻ r, ENNReal.ofReal ((∫ z, ‖current B T (θ r q) (ht r q) z‖^2 ∂white I) +
        (∫ z, ‖current B T (θ r q) (ht r q) z‖^2 ∂white I)) ∂ρ) :
    (∫⁻ w, ∫⁻ q, ENNReal.ofReal (density h q * J w q) ∂photons πk ∂μ) ≤
    ENNReal.ofReal (4*T) * ∫⁻ k, ENNReal.ofReal (‖h k‖^2 / (2*‖k‖)) ∂πk := by
  have md : Measurable (density h) := by unfold density;fun_prop
  have hmeas : Measurable (fun p : Ω × (Spatial × ℝ) =>
      ENNReal.ofReal (density h p.2 * J p.1 p.2)) :=
    ((md.comp measurable_snd).mul hj).ennreal_ofReal
  unfold photons
  rw [lintegral_lintegral_swap hmeas.aemeasurable,←slice πk hp h hm,
    ←lintegral_const_mul _ md.ennreal_ofReal]
  apply lintegral_mono
  intro q
  dsimp only
  have hd : 0 ≤ density h q := by unfold density; positivity
  have hm' : Measurable (fun w => J w q) := hj.comp (measurable_id.prodMk measurable_const)
  simp only [ENNReal.ofReal_mul hd]
  rw [lintegral_const_mul _ hm'.ennreal_ofReal,hc,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans (lintegral_mono (g:=fun _ => ENNReal.ofReal (4*T)) ?_) (by simp)
  intro r
  apply ENNReal.ofReal_le_ofReal
  linarith [single B hT (θ r q) (ht r q)]

end UV.ExcMaxwell

import UV.EvenDescent
import UV.ResumeSpectrumMeasure
import UV.VerifySpectrumComplexStieltjes
import UV.StableDirectedBoundary
import UV.SectorPlaneContourOrdering
import UV.ContinuationVectorialPole

/-! The positive comparison's boundary resolvent in the open upper
frequency half-plane. Continuation starts with the same positive boundary
measure as the Euclidean block. -/
noncomputable section

open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.RevisionSpectrum

/-- Inverse boundary propagator in the Euclidean squared-momentum variable. -/
def bulkInverseSymbol (β b M₂ : ℝ) (x : ℂ) : ℂ :=
  x + b + β * principalSqrt (x + M₂)

private theorem inverse_symbol_analytic {x : ℂ} {β b M₂ : ℝ}
    (hx : x + (M₂ : ℂ) ∈ slitPlane) : AnalyticAt ℂ (bulkInverseSymbol β b M₂) x := by
  have hshift : AnalyticAt ℂ (fun w : ℂ => w + (M₂ : ℂ)) x := analyticAt_id.add analyticAt_const
  have hroot := (principalSqrt_analyticOnNhd_slitPlane _ hx).comp' (f := fun w : ℂ => w + (M₂ : ℂ)) hshift
  exact (analyticAt_id.add analyticAt_const).add (analyticAt_const.mul hroot)

private theorem boundary_spectral_inverse_upper {β b M₂ : ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hg : b < M₂) :
    EqOn (fun x => verifyComplexStieltjes (resumeBulkBoundaryMeasure β b M₂) x *
      bulkInverseSymbol β b M₂ x) (fun _ => 1) verifyUpperStieltjesDomain := by
  have ha := verify_complex_stieltjes_analyticOnNhd (y := 1) zero_lt_one
    (resumeBulkBoundaryMeasure_nonnegative_support hβ hb hg)
    (resumeBulkBoundaryMeasure_stieltjes_integrable hβ hb hg zero_lt_one)
  have hD : AnalyticOnNhd ℂ (bulkInverseSymbol β b M₂) verifyUpperStieltjesDomain :=
    fun z hz => inverse_symbol_analytic (verify_upper_stieltjes_add_nonnegative hz (hb.trans hg).le)
  apply (ha.mul hD).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    verify_upper_stieltjes_preconnected (z₀ := 1) (Or.inl (by simp))
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h => (mem_Ioi.mp ht).ne' (Complex.ofReal_inj.mp (h.trans Complex.ofReal_one.symm))
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp := zero_lt_one.trans (mem_Ioi.mp ht)
  have hmass := resumeBulkBoundaryMeasure_stieltjes hβ hb hg hp
  change diagonalStieltjes _ t = _ at hmass
  change verifyComplexStieltjes _ (t : ℂ) * bulkInverseSymbol β b M₂ (t : ℂ) = 1
  rw [verify_complex_stieltjes_ofReal, hmass, bulkInverseSymbol, ← Complex.ofReal_add t M₂,
    principalSqrt_ofReal (add_nonneg hp.le (hb.trans hg).le)]
  norm_cast
  exact inv_mul_cancel₀ (by positivity)

private theorem slit_add_mass {x : ℂ} (hx : x ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) :
    x + (s : ℂ) ∈ slitPlane := by
  rcases Complex.mem_slitPlane_iff.mp hx with h | h
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using h))

/-- Continuation to both halves of the slit plane. Real spectral weights
fix the conjugation law; the pole-free identity implies absolute integrability. -/
theorem boundary_spectral_resolvent {β b M₂ : ℝ} (hβ : 0 < β) (hb : 0 < b) (hg : b < M₂)
    {x : ℂ} (hx : x ∈ slitPlane) :
    Integrable (verifyStieltjesIntegrand x) (resumeBulkBoundaryMeasure β b M₂) ∧
    bulkInverseSymbol β b M₂ x ≠ 0 ∧
    verifyComplexStieltjes (resumeBulkBoundaryMeasure β b M₂) x = (bulkInverseSymbol β b M₂ x)⁻¹ := by
  let μ := resumeBulkBoundaryMeasure β b M₂
  have hprod : verifyComplexStieltjes μ x * bulkInverseSymbol β b M₂ x = 1 := by
    by_cases hu : x ∈ verifyUpperStieltjesDomain
    · exact boundary_spectral_inverse_upper hβ hb hg hu
    have hneg : x.im < 0 := by
      rcases Complex.mem_slitPlane_iff.mp hx with hp | hn
      · exact False.elim (hu (Or.inl hp))
      · exact lt_of_le_of_ne (le_of_not_gt (fun hp => hu (Or.inr hp))) hn
    have ha := boundary_spectral_inverse_upper hβ hb hg (x := conj x) (Or.inr (by simpa))
    have hconj : verifyComplexStieltjes μ (conj x) = conj (verifyComplexStieltjes μ x) := by
      rw [verifyComplexStieltjes, verifyComplexStieltjes, ← integral_conj]
      simp [verifyStieltjesIntegrand]
    have hr := Complex.conj_cpow (x + M₂) (2⁻¹ : ℂ)
      (Complex.slitPlane_arg_ne_pi (slit_add_mass hx (hb.trans hg).le))
    rw [show conj (2⁻¹ : ℂ) = 2⁻¹ by rw [map_inv₀, Complex.conj_ofNat]] at hr
    have hD : bulkInverseSymbol β b M₂ (conj x) = conj (bulkInverseSymbol β b M₂ x) := by
      simpa [bulkInverseSymbol, principalSqrt] using congrArg
        (fun z => conj x + (b : ℂ) + (β : ℂ) * z) hr
    change verifyComplexStieltjes μ (conj x) * bulkInverseSymbol β b M₂ (conj x) = 1 at ha
    rw [hconj, hD, ← map_mul] at ha
    exact (starRingEnd ℂ).injective (ha.trans (map_one _).symm)
  have hden : bulkInverseSymbol β b M₂ x ≠ 0 := by
    intro h
    simp [h] at hprod
  refine ⟨?_,hden,?_⟩
  · by_contra hi
    simp [verifyComplexStieltjes, μ, integral_undef hi] at hprod
  · calc
      _ = (verifyComplexStieltjes μ x * bulkInverseSymbol β b M₂ x) * (bulkInverseSymbol β b M₂ x)⁻¹ := (mul_inv_cancel_right₀ hden _).symm
      _ = _ := by rw [hprod, one_mul]

/-- Frequency is the oriented GT coefficient. Its imaginary displacement is
made before squaring, so its induced side depends on the real frequency. -/
def bulkFrequencyArgument (k₂ : ℝ) (z : ℂ) : ℂ := k₂ - z^2

theorem bulk_frequency_in_slit {k₂ : ℝ} (hk : 0 ≤ k₂) {z : ℂ} (hz : 0 < z.im) :
    bulkFrequencyArgument k₂ z ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases h : z.re = 0
  · left
    simp [bulkFrequencyArgument, pow_two, Complex.mul_re, h]
    nlinarith [sq_pos_of_pos hz]
  · right
    simp [bulkFrequencyArgument, pow_two, Complex.mul_im]
    exact fun H => (mul_ne_zero h hz.ne') (by linarith)

/-- Each retarded frequency in the upper half-plane gives the actual
Stieltjes transform, with the decaying normal branch. -/
theorem positive_boundary_retarded {β b M₂ : ℝ} (hβ : 0 < β) (hb : 0 < b) (hg : b < M₂)
    (k : UV.SectorPlane.Spatial) {z : ℂ} (hz : 0 < z.im) :
    let x := bulkFrequencyArgument (‖k‖^2) z
    Integrable (fun s : ℝ => (x + (s : ℂ))⁻¹) (resumeBulkBoundaryMeasure β b M₂) ∧
    (∫ s : ℝ, (x + (s : ℂ))⁻¹ ∂resumeBulkBoundaryMeasure β b M₂) =
      (x + b + β * principalSqrt (x + M₂))⁻¹ ∧
    0 < (principalSqrt (x + M₂)).re ∧
    AnalyticAt ℂ (fun ζ => (bulkInverseSymbol β b M₂ (bulkFrequencyArgument (‖k‖^2) ζ))⁻¹) z := by
  let x := bulkFrequencyArgument (‖k‖^2) z
  have hx := bulk_frequency_in_slit (sq_nonneg ‖k‖) hz
  obtain ⟨hi,hn,he⟩ := boundary_spectral_resolvent hβ hb hg hx
  have hs := slit_add_mass hx (hb.trans hg).le
  refine ⟨hi,he,?_,?_⟩
  · rw [principalSqrt_re]
    apply Real.sqrt_pos_of_pos
    rcases Complex.mem_slitPlane_iff.mp hs with hp | hn
    · linarith [norm_nonneg (x + M₂ : ℂ)]
    · have H := Complex.abs_re_lt_norm.mpr hn
      linarith [neg_abs_le (x + (M₂ : ℂ)).re]
  · exact ((inverse_symbol_analytic hs).comp' (f := bulkFrequencyArgument (‖k‖^2)) (analyticAt_const.sub (analyticAt_id.pow 2))).inv hn

end UV.RevisionSpectrum

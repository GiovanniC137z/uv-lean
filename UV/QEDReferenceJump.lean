import UV.QEDReferenceBoundary

/-! Reflection and both directed limits of the actual subtracted QED
reference parameter integral. The spectral density comes from the proved
weighted logarithmic boundary, rather than a prescribed imaginary part. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

namespace UV

theorem qedReferenceScalar_conj {m : ℝ} (hm : 0 < m) (e : ℝ) {z : ℂ}
    (hz : z ∈ bubbleCutDomain m) :
    qedReferenceScalar e m (conj z) = conj (qedReferenceScalar e m z) := by
  have hc : Complex.log ((m^2 : ℝ) : ℂ) = (Real.log (m^2) : ℂ) :=
    (Complex.ofReal_log (sq_nonneg m)).symm
  unfold qedReferenceScalar
  rw [map_mul, ← integral_conj]
  simp only [Complex.conj_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hd := bubble_denominator_slit hm hx hz
  unfold standardBubbleLog
  rw [hc]
  dsimp only
  rw [map_mul]
  simp only [Complex.conj_ofReal]
  congr 1
  have hden : ((m^2 : ℝ) : ℂ)-(bubbleFeynmanWeight x : ℂ)*conj z =
      conj (((m^2 : ℝ) : ℂ)-(bubbleFeynmanWeight x : ℂ)*z) := by simp
  rw [hden, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hd)]
  simp only [map_sub, Complex.conj_ofReal]

theorem qed_reference_lower_boundary_tendsto {m s : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (e : ℝ) :
    Tendsto (fun ε : ℝ => qedReferenceScalar e m ((s : ℂ)-(ε : ℂ)*I))
      (𝓝[>] (0 : ℝ)) (𝓝 (conj (qedReferenceUpperBoundary e m s))) := by
  have h := Complex.continuous_conj.continuousAt.tendsto.comp
    (qed_reference_upper_boundary_tendsto hm hs e)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hz : (s : ℂ)+(ε : ℂ)*I ∈ bubbleCutDomain m := by
    right
    simpa using hεpos.ne'
  have href := qedReferenceScalar_conj hm e hz
  simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← sub_eq_add_neg] using href.symm

def qedReferenceRim (e m s η : ℝ) : ℂ :=
  ((qedReferenceUpperBoundary e m s).re : ℂ) +
    (η : ℂ)*((qedReferenceUpperBoundary e m s).im : ℂ)*I

theorem qed_reference_rim_tendsto {m s η : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (hη : η^2=1) (e : ℝ) :
    Tendsto (fun ε : ℝ => qedReferenceScalar e m ((s : ℂ)+(η*ε : ℝ)*I))
      (𝓝[>] (0 : ℝ)) (𝓝 (qedReferenceRim e m s η)) := by
  rcases sq_eq_one_iff.mp hη with hη | hη
  · subst η
    simpa [qedReferenceRim, Complex.re_add_im] using
      qed_reference_upper_boundary_tendsto hm hs e
  · subst η
    have hr : qedReferenceRim e m s (-1) = conj (qedReferenceUpperBoundary e m s) := by
      apply Complex.ext <;> simp [qedReferenceRim]
    rw [hr]
    simpa only [neg_one_mul, Complex.ofReal_neg, neg_mul, one_mul, sub_eq_add_neg] using
      qed_reference_lower_boundary_tendsto hm hs e

theorem qed_reference_directed_rim_tendsto {m s η : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (hη : η^2=1) (e : ℝ) :
    Tendsto (fun ε : ℝ => Carrier.directedEmbedding
      (qedReferenceScalar e m ((s : ℂ)+(η*ε : ℝ)*I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Carrier.directedEmbedding (qedReferenceRim e m s η))) :=
  directedEmbedding_continuous.continuousAt.tendsto.comp
    (qed_reference_rim_tendsto hm hs hη e)

theorem qed_reference_coefficient_jump (e m s η : ℝ) :
    qedReferenceRim e m s η-qedReferenceRim e m s (-η) =
      2*(η : ℂ)*I*((qedReferenceUpperBoundary e m s).im : ℂ) := by
  unfold qedReferenceRim
  push_cast
  ring

theorem qed_reference_directed_jump (e m s η : ℝ) :
    Carrier.directedEmbedding (qedReferenceRim e m s η)-
        Carrier.directedEmbedding (qedReferenceRim e m s (-η)) =
      Carrier.carrierScalar (2*η : ℝ)*Carrier.directedEmbedding I*
        Carrier.carrierScalar ((qedReferenceUpperBoundary e m s).im : ℂ) := by
  rw [← map_sub, qed_reference_coefficient_jump]
  apply Prod.ext <;> simp [Carrier.directedEmbedding, Carrier.carrierScalar, map_ofNat]

theorem qed_reference_spectral_jump {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s)
    (e η : ℝ) :
    qedReferenceRim e m s η-qedReferenceRim e m s (-η) =
      2*(η : ℂ)*I*((if 4*m^2<s then
        e^2/(12*Real.pi)*(1+2*m^2/s)*Real.sqrt (1-4*m^2/s) else 0 : ℝ) : ℂ) := by
  rw [qed_reference_coefficient_jump, qed_reference_spectrum_with_threshold hm hs]

theorem qed_reference_jump_tendsto {m s η : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (hη : η^2=1) (e : ℝ) :
    Tendsto (fun ε : ℝ =>
      qedReferenceScalar e m ((s : ℂ)+(η*ε : ℝ)*I)-
        qedReferenceScalar e m ((s : ℂ)-(η*ε : ℝ)*I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (2*(η : ℂ)*I*((qedReferenceUpperBoundary e m s).im : ℂ))) := by
  have h := (qed_reference_rim_tendsto hm hs hη e).sub
    (qed_reference_rim_tendsto hm hs (η := -η) (by simpa using hη) e)
  rw [qed_reference_coefficient_jump] at h
  simpa only [neg_mul, Complex.ofReal_neg, ← sub_eq_add_neg] using h

end UV

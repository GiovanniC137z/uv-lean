import UV.ContinueOrderedCurrentRootLines
import UV.CTPacketInput
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The three continuum photon majorants. The singular spatial
factor is integrable in three dimensions. All denominators retain
the real carrier frequency. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.SectorPlane

def ctEnvelopeAt (b : ℕ) (c t p : ℝ) :=
  exp (-(c*p)) / (1+|t|)^2 * (1+(p⁻¹)^b)

def ctEnvelope (b : ℕ) (c : ℝ) (x : OSFourSpace) :=
  let z := orderedPhotonChart x
  ctEnvelopeAt b c z.1 ‖z.2‖

theorem ct_envelope_measurable (b : ℕ) (c : ℝ) : Measurable (ctEnvelope b c) := by
  have h : Measurable (fun z : ℝ × Spatial => ctEnvelopeAt b c z.1 ‖z.2‖) := by
    unfold ctEnvelopeAt
    fun_prop
  exact h.comp orderedPhotonChart.measurable

theorem ct_envelope_nonneg (b : ℕ) (c : ℝ) (x) : 0 ≤ ctEnvelope b c x := by
  simp only [ctEnvelope,ctEnvelopeAt]
  positivity

private theorem inverse_integrable {c : ℝ} (hc : 0<c) {b : ℕ} (hb : b≤2) :
    Integrable (fun p : Spatial => exp (-(c*‖p‖)) * (‖p‖⁻¹)^b) := by
  rw [integrable_fun_norm_addHaar (E:=Spatial) volume
    (f:=fun r : ℝ => exp (-(c*r)) * (r⁻¹)^b)]
  apply (UV.integrable_norm_pow_exp (E:=ℝ) (μ:=volume) hc (2-b)).integrableOn.congr_fun
    _ measurableSet_Ioi
  intro r hr
  have h : 0<r := hr
  simp only [smul_eq_mul,finrank_euclideanSpace_fin,Real.norm_of_nonneg h.le]
  norm_num only [Nat.reduceSub]
  change r^(2-b)*_ = r^2*(exp _*(r⁻¹)^b)
  rw [pow_sub₀ _ h.ne' hb,inv_pow]
  ring

theorem ct_envelope_integrable {c : ℝ} (hc : 0<c) {b : ℕ} (hb : b≤2) :
    Integrable (ctEnvelope b c) := by
  have s : Integrable (fun p : Spatial => exp (-(c*‖p‖)) * (1+(‖p‖⁻¹)^b)) := by
    simpa only [pow_zero,one_mul,mul_add,mul_one] using
      (UV.integrable_norm_pow_exp (E:=Spatial) (μ:=volume) hc 0).add (inverse_integrable hc hb)
  have h : Integrable (fun t : ℝ => ((1+|t|)^2)⁻¹) := by
    refine integrable_inv_one_add_sq.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg t,sq_abs t])
  have i : Integrable (fun z : ℝ × Spatial => ctEnvelopeAt b c z.1 ‖z.2‖) := by
    apply (h.mul_prod s).congr
    exact ae_of_all _ fun z => by simp only [ctEnvelopeAt]; ring
  exact ordered_photon_chart_preserving.integrable_comp_of_integrable i

theorem ct_envelope_moments {c : ℝ} (hc : 0<c) :
    (∀ q, ctEnvelope 0 c q ≤ 2) ∧ Integrable (fun q => (ctEnvelope 1 c q)^2) ∧
    (∀ b ≤ 2, Integrable (ctEnvelope b c)) := by
  have h (p t : ℝ) (hp : 0≤p) : exp (-(c*p)) / (1+|t|)^2 ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr ((exp_le_one_iff.mpr (by nlinarith)).trans
      (by nlinarith [abs_nonneg t]))
  refine ⟨fun q => ?_,(ct_envelope_integrable hc (b:=2) le_rfl).const_mul 2 |>.mono'
    ((ct_envelope_measurable 1 c).pow_const 2).aestronglyMeasurable (ae_of_all _ fun q => ?_),
    fun _ hb => ct_envelope_integrable hc hb⟩
  · simp only [ctEnvelope,ctEnvelopeAt,pow_zero]
    linarith [h _ (orderedPhotonChart q).1 (norm_nonneg (orderedPhotonChart q).2)]
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    let z := orderedPhotonChart q
    let a := exp (-(c*‖z.2‖))/(1+|z.1|)^2
    let p := ‖z.2‖⁻¹
    have hh : a≤1 := h _ _ (norm_nonneg _)
    have hn : 0≤a := by unfold a; positivity
    change (a*(1+p^1))^2 ≤ 2*(a*(1+p^2))
    rw [pow_one,mul_pow]
    exact (mul_le_mul (show a^2≤a by nlinarith) (show (1+p)^2 ≤ 2*(1+p^2) by nlinarith [sq_nonneg (p-1)]) (sq_nonneg _) hn).trans_eq (by ring)

end UV.SectorPlane

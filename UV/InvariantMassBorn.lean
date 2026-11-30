import UV.InvariantMassChannels

/-! Absolute independent-channel integrations of the rank-one mass Born
chain. The variable z is the internal scalar squared-mass parameter. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane
namespace UV.InvariantMass

def freeFactor (J : RestChart) (m : ℝ) (z : ℂ) (x : Channels) : ℂ := ((massSq J m x:ℂ)-z)⁻¹

theorem factor_measurable (J : RestChart) (m : ℝ) (z : ℂ) : Measurable (freeFactor J m z) :=
  ((Complex.continuous_ofReal.measurable.comp (mass_measurable J m)).sub_const z).inv

theorem factor_subthreshold (J : RestChart) {m ζ : ℝ} (hm : 0<m) (hζ : ζ<4*m^2) (x : Channels) :
    ‖freeFactor J m ζ x‖≤(4*m^2-ζ)⁻¹ := by
  have h := mass_gap J hm x
  simp only [freeFactor,←Complex.ofReal_sub,←Complex.ofReal_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sub_pos.mpr (hζ.trans_le h)))]
  exact inv_anti₀ (sub_pos.mpr hζ) (sub_le_sub_right h ζ)

theorem factor_off_real (J : RestChart) (m : ℝ) {z : ℂ} (hz : z.im≠0) (x : Channels) :
    ‖freeFactor J m z x‖ ≤ |z.im|⁻¹ := by
  rw [freeFactor,norm_inv]
  apply inv_anti₀ (abs_pos.mpr hz)
  simpa using Complex.abs_im_le_norm ((massSq J m x:ℂ)-z)

/-- The high-mass region stays uniformly bounded even for a real scattering
energy. Finite on-shell boundary values require their own distributional analysis. -/
theorem factor_high_mass (J : RestChart) (m : ℝ) (z : ℂ) (x : Channels) (hx : z.re+1≤massSq J m x) :
    ‖freeFactor J m z x‖ ≤ 1 := by
  rw [freeFactor,norm_inv]
  apply inv_le_one_of_one_le₀
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.sub_re,Complex.ofReal_re]; linarith

def bornChain (J : RestChart) (m : ℝ) (z : ℂ) (N : ℕ) (X : Fin N → Channels) :=
  ∏ i, freeFactor J m z (X i)

theorem born_chain_bound (J : RestChart) (m : ℝ) (z : ℂ) {P : Measure Channels} [IsProbabilityMeasure P]
    {C : ℝ} (hb : ∀ x, ‖freeFactor J m z x‖≤C) (N : ℕ) :
    let Q := Measure.pi (fun _ : Fin N => P)
    Integrable (bornChain J m z N) Q ∧ (∫ X, ‖bornChain J m z N X‖ ∂Q)≤C^N ∧
      (∫ X, bornChain J m z N X ∂Q)=(∫ x, freeFactor J m z x ∂P)^N := by
  intro Q
  have hi : Integrable (freeFactor J m z) P :=
    Integrable.of_bound (factor_measurable J m z).aestronglyMeasurable C (ae_of_all _ hb)
  have hI : Integrable (bornChain J m z N) Q := Integrable.fintype_prod (fun _ => hi)
  refine ⟨hI,?_,?_⟩
  · calc
      _ ≤ ∫ _ : Fin N → Channels, C^N ∂Q := by
        apply integral_mono hI.norm (integrable_const _)
        intro X
        simp only [bornChain,norm_prod]
        simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (freeFactor J m z (X i))) (fun i _ => hb (X i))
      _ = _ := by simp [Q]
  · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (integral_fintype_prod_eq_prod (μ := fun _ : Fin N => P) (fun _ => freeFactor J m z))

theorem prepared_born (J : RestChart) {m L : ℝ} (hm : 0<m) (hL : 0<L) {c : ℕ → ℂ}
    (hc : HasSum (fun n => ‖c n‖^2) 1) (N : ℕ) :
    let P := channelLaw L c
    let Q := Measure.pi (fun _ : Fin N => P)
    (∀ ζ : ℝ, ζ<4*m^2 → Integrable (bornChain J m ζ N) Q ∧
      (∫ X, ‖bornChain J m ζ N X‖ ∂Q) ≤ ((4*m^2-ζ)⁻¹)^N ∧
      (∫ X, bornChain J m ζ N X ∂Q) = (∫ x, freeFactor J m ζ x ∂P)^N) ∧
    (∀ z : ℂ, z.im≠0 → Integrable (bornChain J m z N) Q ∧
      (∫ X, ‖bornChain J m z N X‖ ∂Q) ≤ (|z.im|⁻¹)^N ∧
      (∫ X, bornChain J m z N X ∂Q) = (∫ x, freeFactor J m z x ∂P)^N) := by
  letI := channels_normalized hL hc
  exact ⟨fun ζ hζ => born_chain_bound J m ζ (factor_subthreshold J hm hζ) N,
    fun z hz => born_chain_bound J m z (factor_off_real J m hz) N⟩

end UV.InvariantMass

import UV.LocalLaurentInverse
import UV.JordanResidueAnalytic
import UV.ContinueWilsonChargedRim

/-! Matching at an isolated pole of an admitted scalar character. The
covariance and its inverse need only be reciprocal on a punctured
neighborhood. Values of the covariance at the pole play no role. -/
noncomputable section
open Filter Set
open scoped Topology
namespace UV

/-- The displayed reciprocal is the holomorphic extension of the reciprocal
of an independently specified covariance with this punctured Laurent germ. -/
theorem laurent_covariance_reciprocal {C H : ℂ → ℂ} {p Z : ℂ}
    (hZ : Z ≠ 0) (hH : AnalyticAt ℂ H p)
    (hC : C =ᶠ[𝓝[≠] p] fun z => Z / (z-p) + H z) :
    let F := localLaurentReciprocal p Z H
    AnalyticAt ℂ F p ∧ F p = 0 ∧ HasDerivAt F Z⁻¹ p ∧
      ∀ᶠ z in 𝓝[≠] p, F z * C z = 1 := by
  obtain ⟨hA,h₀,hD,_,hden⟩ := local_laurent_inverse hZ hH
  refine ⟨hA,h₀,hD,?_⟩
  filter_upwards [hC, hden.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hc hn hz
  change z ≠ p at hz
  rw [hc]
  dsimp only [localLaurentReciprocal]
  unfold localLaurentDenominator at hn ⊢
  field_simp [hn, sub_ne_zero.mpr hz]

/-- A genuine analytic reciprocal has the specified simple zero and inverse
residue derivative exactly when the original covariance has this Laurent
germ. The reverse implication constructs the analytic regular part by two
divided differences, permitting arbitrary values at the deleted point. -/
theorem reciprocal_simple_zero_iff_laurent_germ {C F : ℂ → ℂ} {p Z : ℂ}
    (hZ : Z ≠ 0) (hF : AnalyticAt ℂ F p)
    (hCF : ∀ᶠ z in 𝓝[≠] p, F z * C z = 1) :
    (∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ C =ᶠ[𝓝[≠] p] fun z => Z / (z-p) + H z) ↔
      F p = 0 ∧ HasDerivAt F Z⁻¹ p := by
  constructor
  · rintro ⟨H,hH,hC⟩
    obtain ⟨hA,h₀,hD,hR⟩ := laurent_covariance_reciprocal hZ hH hC
    have he : F =ᶠ[𝓝 p] localLaurentReciprocal p Z H := by
      apply (hF.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hA.continuousAt).mp
      filter_upwards [hCF,hR] with z h₁ h₂
      exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h₁) (h₁.trans h₂.symm)
    exact ⟨he.eq_of_nhds.trans h₀, hD.congr_of_eventuallyEq he⟩
  · rintro ⟨h₀,hD⟩
    let G := fun z => (dslope F p z)⁻¹
    have hG : AnalyticAt ℂ G p := (analyticAt_dslope_of_analyticAt hF hF).inv
      (by rw [dslope_same, hD.deriv]; exact inv_ne_zero hZ)
    have hGp : G p = Z := by simp [G, dslope_same, hD.deriv]
    refine ⟨dslope G p, analyticAt_dslope_of_analyticAt hG hG, ?_⟩
    filter_upwards [hCF,self_mem_nhdsWithin] with z hc hz
    change z ≠ p at hz
    have hfz : F z ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have hcz : C z = (F z)⁻¹ := by
      field_simp [hfz]
      simpa [mul_comm] using hc
    rw [dslope_of_ne G hz, slope_def_module, hGp, hcz]
    dsimp only [G]
    rw [dslope_of_ne F hz, slope_def_module, h₀, sub_zero]
    simp only [smul_eq_mul]
    field_simp [hfz, sub_ne_zero.mpr hz]
    ring

/-- For a general analytic tree inverse and supplied loop correction, the
two matching equations characterize the actual simple pole of their local
reciprocal. This does not identify the correction with a reference-tree
self-energy. -/
theorem tree_matching_iff_laurent_germ {C K sigma : ℂ → ℂ} {p Z : ℂ}
    (hZ : Z ≠ 0) (hK : AnalyticAt ℂ K p) (hsigma : AnalyticAt ℂ sigma p)
    (hCF : ∀ᶠ z in 𝓝[≠] p, (K z - sigma z) * C z = 1) :
    (∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ C =ᶠ[𝓝[≠] p] fun z => Z / (z-p) + H z) ↔
      K p - sigma p = 0 ∧ Z⁻¹ = deriv K p - deriv sigma p := by
  have hd := hK.differentiableAt.hasDerivAt.sub hsigma.differentiableAt.hasDerivAt
  have h := reciprocal_simple_zero_iff_laurent_germ (F := fun z => K z - sigma z) hZ (hK.sub hsigma) hCF
  refine h.trans ⟨fun ⟨h₀,hD⟩ => ⟨h₀,hD.unique hd⟩, fun ⟨h₀,hD⟩ => ⟨h₀,hD ▸ hd⟩⟩

/-- With the reference inverse z−m₀² both the pole position and residue
conditions are consequences of the same local reciprocal, and together
they suffice for the admitted covariance to have that Laurent pole. -/
theorem finite_dyson_matching_iff_laurent_germ {C sigma : ℂ → ℂ} {p Z : ℂ} (m₀sq : ℂ)
    (hZ : Z ≠ 0) (hsigma : AnalyticAt ℂ sigma p)
    (hCF : ∀ᶠ z in 𝓝[≠] p, (z - m₀sq - sigma z) * C z = 1) :
    (∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ C =ᶠ[𝓝[≠] p] fun z => Z / (z-p) + H z) ↔
      p - m₀sq - sigma p = 0 ∧ Z⁻¹ = 1 - deriv sigma p := by
  have hd : deriv (fun z : ℂ => z - m₀sq) p = 1 := ((hasDerivAt_id p).sub_const m₀sq).deriv
  simpa only [hd] using tree_matching_iff_laurent_germ (K := fun z => z - m₀sq)
    hZ (analyticAt_id.sub analyticAt_const) hsigma hCF

namespace SectorPlane
open UV.Carrier
variable {E : Type*} [NormedAddCommGroup E]

/-- Evaluate independent coefficient germs on the two characters of the
actual sector-plane pole argument at a common positive height. -/
def Plane.laurentCharacterPair (d : Plane E) (ε : Evolution) (p : ℝ)
    (plus minus : ℂ → ℂ) (h : Height) : QuotientCarrier :=
  let z := quotientCharacterEquiv (d.poleDenominator ε h p)
  quotientCharacterEquiv.symm (plus z.1, minus z.2)

private theorem Plane.pole_character_punctured (d : Plane E) (ε : Evolution) (p : ℝ) :
    let z := fun h => quotientCharacterEquiv (d.poleDenominator ε h p)
    Tendsto (fun h => (z h).1) poleBoundaryHeights (𝓝[≠] (p : ℂ)) ∧
    Tendsto (fun h => (z h).2) poleBoundaryHeights (𝓝[≠] (p : ℂ)) := by
  have H := d.pole_character_limits ε p (F := id) (v := (p : ℂ))
    (tendsto_id.mono_right nhdsWithin_le_nhds)
  have hn {z : ℂ} (h : z.im ≠ 0) : z ≠ (p : ℂ) := fun e => h (e ▸ Complex.ofReal_im p)
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨H.fst_nhds, Eventually.of_forall fun h =>
    hn (d.pole_characters_nonreal ε p h).1⟩, tendsto_nhdsWithin_iff.mpr
    ⟨H.snd_nhds, Eventually.of_forall fun h => hn (d.pole_characters_nonreal ε p h).2⟩⟩

/-- Near a common real mass shell, the two independently continued local
reciprocals invert the full numerator-stripped covariance in the quotient.
The perturbed denominator retains the fixed plane unit and common height. -/
theorem Plane.two_character_laurent_inverse (d : Plane E) (ε : Evolution) (p : ℝ)
    {C₁ C₂ H₁ H₂ : ℂ → ℂ} {Z₁ Z₂ : ℂ} (hz₁ : Z₁ ≠ 0) (hz₂ : Z₂ ≠ 0)
    (ha₁ : AnalyticAt ℂ H₁ (p : ℂ)) (ha₂ : AnalyticAt ℂ H₂ (p : ℂ))
    (hc₁ : C₁ =ᶠ[𝓝[≠] (p : ℂ)] fun z => Z₁ / (z-p) + H₁ z)
    (hc₂ : C₂ =ᶠ[𝓝[≠] (p : ℂ)] fun z => Z₂ / (z-p) + H₂ z) :
    ∀ᶠ h in poleBoundaryHeights, d.laurentCharacterPair ε p (localLaurentReciprocal p Z₁ H₁)
      (localLaurentReciprocal p Z₂ H₂) h * d.laurentCharacterPair ε p C₁ C₂ h = 1 := by
  obtain ⟨hp,hm⟩ := d.pole_character_punctured ε p
  filter_upwards [hp.eventually (laurent_covariance_reciprocal hz₁ ha₁ hc₁).2.2.2,
    hm.eventually (laurent_covariance_reciprocal hz₂ ha₂ hc₂).2.2.2] with h h₁ h₂
  apply quotientCharacterEquiv.injective
  simp [Plane.laurentCharacterPair, Prod.ext_iff, h₁, h₂]

/-- Multiplication by the vectorial displacement extracts both residues
on one positive-height approach. Neither residue is assumed real, equal
to the other, or fixed by a physical normalization. -/
theorem Plane.two_character_laurent_residues (d : Plane E) (ε : Evolution) (p : ℝ)
    {C₁ C₂ H₁ H₂ : ℂ → ℂ} (Z₁ Z₂ : ℂ)
    (ha₁ : AnalyticAt ℂ H₁ (p : ℂ)) (ha₂ : AnalyticAt ℂ H₂ (p : ℂ))
    (hc₁ : C₁ =ᶠ[𝓝[≠] (p : ℂ)] fun z => Z₁ / (z-p) + H₁ z)
    (hc₂ : C₂ =ᶠ[𝓝[≠] (p : ℂ)] fun z => Z₂ / (z-p) + H₂ z) :
    Tendsto (fun h => d.poleDenominator ε h 0 * d.laurentCharacterPair ε p C₁ C₂ h)
      poleBoundaryHeights (𝓝 (quotientCharacterEquiv.symm (Z₁,Z₂))) := by
  have scalar {C H : ℂ → ℂ} {Z : ℂ} (ha : AnalyticAt ℂ H (p : ℂ))
      (hc : C =ᶠ[𝓝[≠] (p : ℂ)] fun z => Z / (z-p) + H z) :
      Tendsto (fun z => (z-p) * C z) (𝓝[≠] (p : ℂ)) (𝓝 Z) := by
    have hcont : ContinuousAt (fun z : ℂ => Z + (z-p)*H z) p :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul ha.continuousAt)
    have hh : Tendsto (fun z : ℂ => Z + (z-p)*H z) (𝓝[≠] (p : ℂ)) (𝓝 Z) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    apply hh.congr'
    filter_upwards [hc,self_mem_nhdsWithin] with z hz hne
    change z ≠ (p : ℂ) at hne
    rw [hz]
    field_simp [sub_ne_zero.mpr hne]
  obtain ⟨hp,hm⟩ := d.pole_character_punctured ε p
  have H := ((scalar ha₁ hc₁).comp hp).prodMk_nhds ((scalar ha₂ hc₂).comp hm)
  refine (quotientCharacterIsometry.symm.continuousAt.tendsto.comp H).congr fun h => ?_
  apply quotientCharacterEquiv.injective
  have cancel (v : Algebra) : quotientCharacterEquiv (quotientCharacterIsometry.symm v) = v :=
    quotientCharacterEquiv.apply_symm_apply v
  dsimp only [Function.comp_apply]
  rw [cancel]
  simp [Plane.laurentCharacterPair, Plane.poleDenominator, directed]

end SectorPlane
end UV

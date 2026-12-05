import UV.ChargedPositiveLowest
import UV.OpticalCurrentWilson

/-! Ground-sector projections of the physical optical current for every integer
angular character. Positive and negative characters have the same angular
potential. The outgoing ground is constructed at the coefficient ell². -/

noncomputable section
open MeasureTheory Real Filter Set Matrix UV.SectorPlane
open scoped Topology ENNReal InnerProductSpace
namespace UV.OpticalCurrentCone

private theorem character_scale {ell : ℤ} (he : ell ≠ 0) : 0 < |(ell : ℝ)|/3 :=
  div_pos (abs_pos.mpr (by exact_mod_cast he)) (by norm_num)

/-- Bottom spectral energy of each of the actual unitarized radial sectors. -/
def characterEnergy (ell : ℤ) : ℝ :=
  if h : ell = 0 then UV.OpticalPairVolume.neutralFrequency^2
  else ‖UV.CollarEigenmode.greenOperator (character_scale h)‖⁻¹

/-- The unitarizing map is multiplication by r². The auxiliary clamp merely
extends the resulting physical weighted profile measurably off the interval. -/
theorem charged_character_ground {ell : ℤ} (he : ell ≠ 0) :
    ∃ χ u g : ℝ → ℝ,
      UV.CollarEigenmode.NormalizedDirichletMode |(ell:ℝ)| (characterEnergy ell) u g ∧
      (∀ r ∈ Ioo (0:ℝ) 1, χ r = u r / r^2) ∧ Measurable χ ∧
      (∀ r ∈ Ioo (0:ℝ) 1, 0 < χ r) ∧ Integrable (fun r => r^4*χ r^2) interior ∧
      (∫ r, r^4*χ r^2 ∂interior) = 1 := by
  obtain ⟨u,g,hm,hp⟩ := UV.CollarEigenmode.lowest_positive_mode (character_scale he)
  have hmode : UV.CollarEigenmode.NormalizedDirichletMode |(ell:ℝ)| (characterEnergy ell) u g := by
    simpa only [characterEnergy,dif_neg he,show 3*(|(ell:ℝ)|/3) = |(ell:ℝ)| by ring] using hm
  let b := fun r : ℝ => min (max 0 r) 1
  have hb : Continuous b := (continuous_const.max continuous_id).min continuous_const
  have hrange (r : ℝ) : b r ∈ Icc (0:ℝ) 1 := ⟨le_min (le_max_left _ _) zero_le_one,min_le_right _ _⟩
  let χ := fun r => u (b r) / r^2
  have hχ : Measurable χ := (hmode.cont.comp_continuous hb hrange).measurable.div (measurable_id.pow_const _)
  have hχeq (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : χ r = u r/r^2 := by
    simp [χ,b,max_eq_right hr.1.le,min_eq_left hr.2.le]
  have hw : (∫ r, r^4*χ r^2 ∂interior) = 1 := by
    rw [←hmode.normalized, ←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := 1))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [hχeq r hr]
    field_simp [hr.1.ne']
  have hi : Integrable (fun r => r^4*χ r^2) interior := by
    by_contra hn
    exact one_ne_zero (hw.symm.trans (integral_undef hn))
  exact ⟨χ,u,g,hmode,hχeq,hχ,fun r hr => (hχeq r hr).symm ▸ div_pos (hp r hr) (sq_pos_of_pos hr.1),hi,hw⟩

/-- Every integer character now has a genuine selected outgoing ground profile,
with exactly the neutral profile at zero character. The positive atom and the
finite positive continuum and box masses arise from the same Wilson insertion. -/
theorem actual_character_current_atom {κ m v L : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) (hL : 0 < L)
    (ell : ℤ) (u : UnitVector Three) (P : Three) (trans : inner ℝ P u.val = 0) :
    ∃ χ : ℝ → ℝ, (ell = 0 → χ = neutralProfile) ∧
      (ell ≠ 0 → ∃ f g, UV.CollarEigenmode.NormalizedDirichletMode |(ell:ℝ)| (characterEnergy ell) f g ∧
        ∀ r ∈ Ioo (0:ℝ) 1, χ r = f r/r^2) ∧
      let E := 2*m+characterEnergy ell-characterEnergy 0
      let τ := calibratedWidth κ
      let W := fun k => transitionSquare (projected (radialOverlap neutralProfile χ) (fun r => sqrt (τ r)) τ v u P k)
      let box := fun n => W (UV.SectorPlane.orderedTorusMomentum (fun _ => 2*π/L) n)
      let ρ := ENNReal.ofReal ((∫ k,W k)/(2*π)^3) • Measure.dirac E
      let ρbox := ENNReal.ofReal ((∑' n,box n)/L^3) • Measure.dirac E
      Integrable W ∧ Summable box ∧ 0 < ρ {E} ∧ 0 < ρbox {E} ∧
        (E < ‖P‖ → 0 < ρ (Iio ‖P‖) ∧ 0 < ρbox (Iio ‖P‖)) := by
  have hχ (χ : ℝ → ℝ) (hm : Measurable χ) (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 < χ r)
      (hi : Integrable (fun r => r^4*χ r^2) interior) :=
    calibrated_angular_band hκ hv hL m ell characterEnergy hm hp hi u P trans
  obtain ⟨χ, hz, hn, hm, hp, hi⟩ : ∃ χ : ℝ → ℝ, (ell = 0 → χ = neutralProfile) ∧
      (ell ≠ 0 → ∃ f g, UV.CollarEigenmode.NormalizedDirichletMode |(ell:ℝ)| (characterEnergy ell) f g ∧
        ∀ r ∈ Ioo (0:ℝ) 1, χ r = f r/r^2) ∧
      Measurable χ ∧ (∀ r ∈ Ioo (0:ℝ) 1, 0 < χ r) ∧ Integrable (fun r => r^4*χ r^2) interior := by
    by_cases e : ell = 0
    · obtain ⟨hm,hp,_,hi,_⟩ := neutral_profile_normalized
      exact ⟨neutralProfile,fun _ => rfl,fun ne => (ne e).elim,hm,hp,hi⟩
    · obtain ⟨χ,f,g,hf,hfg,hm,hp,hi,_⟩ := charged_character_ground e
      exact ⟨χ,fun eq => (e eq).elim, fun _ => ⟨f,g,hf,hfg⟩,hm,hp,hi⟩
  refine ⟨χ,hz,hn,?_⟩
  intro E τ W box ρ ρbox
  obtain ⟨hI,hS,hB,_,hA,hcone,_⟩ := hχ χ hm hp hi
  have hw : 0 < ENNReal.ofReal ((∑' n,box n)/L^3) := ENNReal.ofReal_pos.mpr hB
  refine ⟨hI,hS,hA,?_,fun out => ⟨hcone out,?_⟩⟩
  · simpa [ρbox,Measure.smul_apply] using hw
  · simpa [ρbox,Measure.smul_apply,Measure.dirac_apply_of_mem (show E ∈ Iio ‖P‖ from out)] using hw

end UV.OpticalCurrentCone

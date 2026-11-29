import UV.HeatLinkPhotonTails

/-! Integrated absolute photon-window estimates. Each restricted time is
independent; every edge sees the same radial variable. -/

noncomputable section
open MeasureTheory Real Set UV.HeatLinkGround UV.HeatLinkDeterminant
namespace UV.HeatLinkMarks

def slicedMass {G b} (R : Routing G b) (m α : ℝ) (E : Finset (Fin G.photons))
    (δ : Fin G.photons → ℝ) (W : G.Modes b → ℝ) (r : ℝ) :=
  ∑' z, W z*restrictedMass R m (sqrt (r^α)) r E δ z

theorem depth_from_sum {G b} (R : Routing G b) {m α d q energy c : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-energy)*u r) r)
    (h : 2*α<d-1) (hc : 0<c) (hmargin : c<2*q/(d-1)) (budget : G.Modes b → ℝ)
    (hfixed : ∃ C N : ℝ, 0≤C ∧ 0≤N ∧ ∀ r : ℝ, r∈Ioc (0:ℝ) 1 →
      ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E,0≤δ i) →
      ∀ (W : G.Modes b → ℝ), (∀ z, 0≤W z) → (∀ z, W z≤budget z) →
      let F := fun z => W z*restrictedMass R m (sqrt (r^α)) r E δ z
      Summable F ∧ (∑' z, F z) ≤ (C*(∏ i∈E, δ i))*exp (-N*log r)) :
    ∃ B : ℝ, 0≤B ∧ ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E,0≤δ i) →
    ∀ (W : G.Modes b → ℝ), (∀ z, 0≤W z) → (∀ z, W z≤budget z) →
    let F := fun r => tiltedDensity b m α 0 u r * slicedMass R m α E δ W r
    IntegrableOn F (Ioc 0 1) ∧ ∀ η : ℝ, 0<η → η≤1 →
      (∫ r in Ioc (0:ℝ) 1 ∩ {r | r^α<η}, F r) ≤ B*exp (-c*η^(-(d-1)/α))*(∏ i∈E, δ i) := by
  obtain ⟨C,N,hC,hN,H⟩ := hfixed
  obtain ⟨D,hD,hi,ht⟩ := charged_lapse_tail b hm hα hd hq u g huc hz hp hu hg h hN hc hmargin
  refine ⟨C*D,mul_nonneg hC hD.le,?_⟩
  intro E δ hδ W hW hWM F
  let P := ∏ i∈E, δ i
  have hP : 0≤P := Finset.prod_nonneg hδ
  have H' (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) := H r hr E δ hδ W hW hWM
  have hpos (z : G.Modes b) (r : ℝ) : 0≤W z*restrictedMass R m (sqrt (r^α)) r E δ z :=
    mul_nonneg (hW z) (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i hi => (window_bounds (hδ i hi) _).1))
  have ht0 (r : ℝ) : 0≤tiltedDensity b m α 0 u r := mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hbound (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) : F r ≤ (C*P)*tiltedDensity b m α N u r := by
    apply (mul_le_mul_of_nonneg_left (H' r hr).2 (ht0 r)).trans_eq
    simp only [P,tiltedDensity,zero_mul,sub_eq_add_neg,exp_add,neg_mul,neg_zero,exp_zero]; ring
  let x := fun r : ℝ => if 0<r then r else 1
  have hx : Measurable x := Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  have hxpos (r) : 0<x r := by dsimp [x]; split <;> positivity
  let f := fun z : G.Modes b => fun r : ℝ =>
    W z*restrictedMass R m (sqrt ((x r)^α)) (x r) E δ z
  have hf (z) : Measurable (f z) := measurable_const.mul
    (((routed_term_param R hm (continuous_sqrt.measurable.comp (hx.pow_const α))
      (fun r => sqrt_pos.mpr (rpow_pos_of_pos (hxpos r) α)) hx z).norm).mul_const _)
  have hsum := (Measurable.ennreal_tsum (fun z => (hf z).ennreal_ofReal)).ennreal_toReal
  have hmeas : AEStronglyMeasurable (slicedMass R m α E δ W) (volume.restrict (Ioc 0 1)) := by
    apply hsum.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [f,x,if_pos hr.1,←ENNReal.ofReal_tsum_of_nonneg (fun z => hpos z r) (H' r hr).1,
      ENNReal.toReal_ofReal (tsum_nonneg (fun z => hpos z r)),slicedMass]
  have hlog : Measurable (powerLog b m α) := (radialVacuumLog_measurable b m 1).comp (measurable_id.pow_const α)
  have hFm : AEStronglyMeasurable F (volume.restrict (Ioc 0 1)) := by
    simpa only [F,tiltedDensity,zero_mul,sub_zero] using
      ((((huc.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        (measurable_exp.comp hlog).aestronglyMeasurable).mul hmeas
  have hI : IntegrableOn F (Ioc 0 1) := (hi.const_mul (C*P)).mono' hFm
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
      rw [Real.norm_of_nonneg (mul_nonneg (ht0 r) (tsum_nonneg (fun z => hpos z r)) : 0≤F r)]; exact hbound r hr)
  refine ⟨hI,fun η hη hη₁ => ?_⟩
  let S := Ioc (0:ℝ) 1 ∩ {r | r^α<η}
  have hS : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_lt (measurable_id.pow_const α) measurable_const)
  apply (setIntegral_mono_on (hI.mono_set (inter_subset_left (t := {r:ℝ | r^α<η})))
    ((hi.mono_set inter_subset_left).const_mul (C*P)) hS (fun r hr => hbound r hr.1)).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (ht η hη hη₁) (mul_nonneg hC hP)).trans_eq (by dsimp only [P]; ring)

theorem sliced_depth {G b} (R : Routing G b) {m α d q energy c : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-energy)*u r) r)
    (h : 2*α<d-1) (hc : 0<c) (hmargin : c<2*q/(d-1)) (M : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E,0≤δ i) →
    ∀ (W : G.Modes b → ℝ), (∀ z, 0≤W z) → (∀ z, W z≤photonMoment (G := G) M z.1) →
    let F := fun r => tiltedDensity b m α 0 u r * slicedMass R m α E δ W r
    IntegrableOn F (Ioc 0 1) ∧ ∀ η : ℝ, 0<η → η≤1 →
      (∫ r in Ioc (0:ℝ) 1 ∩ {r | r^α<η}, F r) ≤ B*exp (-c*η^(-(d-1)/α))*(∏ i∈E, δ i) := by
  apply depth_from_sum R hm hα hd hq u g huc hz hp hu hg h hc hmargin
  obtain ⟨C,N,hC,hN,H⟩ := weighted_photon_sum (G := G) (b := b) hm hα M
  exact ⟨C,N,hC,hN,H R⟩

end UV.HeatLinkMarks

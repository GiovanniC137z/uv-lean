import UV.SelectionFinishFibre

/-! Integrating the fibre transfer over the lifted displacement. The
exceptional zero separation has zero volume. The endpoint heat mass
controls the integral before exchanging its order with the path law. -/
noncomputable section
namespace UV.SeamAngular
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.OpticalPairVolume
open UV.OpticalCurrentCone UV.SeamResummed UV.NeutralTipPair UV.NeutralTipCharge UV.NeutralTipMaxwell UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace
open private UV.OpticalPairVolume.suffix UV.OpticalPairVolume.suffix_at_zero UV.OpticalPairVolume.suffix_cost
  from UV.NeutralFinishSlab
open private UV.OpticalPairVolume.weighted UV.OpticalPairVolume.weighted_measurable
  UV.OpticalPairVolume.weighted_point UV.OpticalPairVolume.weighted_integral from UV.TipFinishFibre
open private UV.NeutralTipPair.heat_mass from UV.NeutralTipPairEndpoint
open private UV.SeamResummed.physical_cost_data from UV.NeutralTipContinuousCharge
open private selection_slice_limit from UV.SelectionFinishFibre


private theorem space_integrable {T s κ : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T) (hk : 0<κ)
    (b : CellBasis) (e : ℝ) (w : RadialHistory T→ℝ) (mw : Measurable w)
    {C : ℝ} (bw : ∀ p,w p∈Icc 0 C) :
    Integrable (fun y : RadialHistory T × Spatial => w y.1 *
      UV.OpticalPairVolume.weighted b κ e (UV.OpticalPairVolume.suffix hs y.1) y.2)
      ((neutralContinuousRadialLaw hT).prod volume) := by
  let F := fun p z => w p * UV.OpticalPairVolume.weighted b κ e (UV.OpticalPairVolume.suffix hs p) z
  letI := neutral_continuous_radial_probability hT
  have ms : Measurable (UV.OpticalPairVolume.suffix hs) := by
    have cs : Continuous (UV.OpticalPairVolume.suffix hs) := by
      apply Continuous.subtype_mk
      exact (ContinuousMap.continuous_precomp (Z:=ℝ)
        (⟨fun t => s+t,continuous_const.add continuous_id⟩ : C(ℝ,ℝ))).comp continuous_subtype_val
    exact cs.measurable
  have m : Measurable (Function.uncurry F) := (mw.comp measurable_fst).mul
    ((UV.OpticalPairVolume.weighted_measurable (sub_pos.mpr hs.2) hk b e).comp
      ((ms.comp measurable_fst).prodMk measurable_snd))
  have h (p : RadialHistory T) := UV.NeutralTipPair.heat_mass
    (mul_pos hk (p.property s ⟨hs.1.le,hs.2.le⟩))
  have pt (p : RadialHistory T) (z : Spatial) : ‖F p z‖ ≤ w p * heatDensity (κ*p.val s) z := by
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (bw _).1]
    apply mul_le_mul_of_nonneg_left _ (bw _).1
    simpa only [UV.OpticalPairVolume.suffix_at_zero] using
      UV.OpticalPairVolume.weighted_point (sub_pos.mpr hs.2) hk b e (UV.OpticalPairVolume.suffix hs p) z
  have i (p) : Integrable (F p) :=
    ((h p).1.const_mul (w p)).mono' (m.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall (pt p))
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  refine ⟨.of_forall i,?_⟩
  apply Integrable.of_bound (C:=C) m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  apply (integral_mono (i p).norm ((h p).1.const_mul (w p)) (pt p)).trans
  rw [integral_const_mul,(h p).2,mul_one]
  exact (bw p).2

private theorem mark_integral {T s κ : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T) (hk : 0<κ)
    (b : CellBasis) (e : ℝ) (w : RadialHistory T→ℝ) (m : Measurable w)
    {C : ℝ} (bw : ∀ p,w p∈Icc 0 C) :
    (∫ z, ∫ p,w p * UV.OpticalPairVolume.weighted b κ e (UV.OpticalPairVolume.suffix hs p) z
      ∂neutralContinuousRadialLaw hT) =
    (∫ y : NeutralHopSample T,w y.1 * exp (-(e^2*cellTimedCost b (s,y)))
      ∂(neutralContinuousRadialLaw hT).prod (heatStepLaw κ)) := by
  let μ := neutralContinuousRadialLaw hT
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  let F := fun p z => w p * UV.OpticalPairVolume.weighted b κ e (UV.OpticalPairVolume.suffix hs p) z
  obtain ⟨mc,nn⟩ := UV.SeamResummed.physical_cost_data hT b
  have i : Integrable (fun y : NeutralHopSample T => w y.1 * exp (-(e^2*cellTimedCost b (s,y))))
      (μ.prod (heatStepLaw κ)) := by
    apply Integrable.of_bound (C:=C) ((m.comp measurable_fst).mul
      ((mc.comp measurable_prodMk_left).const_mul (e^2)).neg.exp).aestronglyMeasurable
    apply ae_of_all
    intro y
    simp only [Function.comp_apply]
    rw [norm_mul,Real.norm_of_nonneg (bw y.1).1,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_right (bw y.1).1
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (nn _))))).trans (bw y.1).2
  have intF : Integrable (Function.uncurry F) (μ.prod volume) := space_integrable hT hs hk b e w m bw
  rw [←integral_integral_swap intF]
  change (∫ p,∫ z,F p z ∂volume ∂μ) =
    (∫ y : NeutralHopSample T,w y.1 * exp (-(e^2*cellTimedCost b (s,y))) ∂μ.prod (heatStepLaw κ))
  rw [integral_prod _ i]
  apply integral_congr_ae
  filter_upwards [neutral_continuous_radial_wall hT] with p hw
  have h0 : (UV.OpticalPairVolume.suffix hs p).val 0 ≤ 1 := by
    rw [UV.OpticalPairVolume.suffix_at_zero]
    exact hw s ⟨hs.1.le,hs.2.le⟩
  unfold F
  rw [integral_const_mul,UV.OpticalPairVolume.weighted_integral (sub_pos.mpr hs.2) hk b e _ h0,
    integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => congrArg (fun t => exp (-(e^2*t))) (UV.OpticalPairVolume.suffix_cost hs b (p,y))

variable {V : ℝ→ℝ} (mV : Measurable V) (pV : ∀ r,0≤V r)

private theorem from_limit (A : Spatial→ℕ→ℂ) (F : Spatial→ℝ)
    (h : ∀ z,z≠0 → Tendsto (A z) atTop (𝓝 (F z : ℂ))) :
    (∀ z : Spatial,z≠0 → ∃ a,Tendsto (A z) atTop (𝓝 a)) ∧
      (∫ z,limUnder atTop (A z)) = (↑(∫ z,F z):ℂ) := by
  have zero : ∀ᵐ z : Spatial ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Set.setOf_eq_eq_singleton] using (measure_singleton (μ:=volume) (0:Spatial))
  refine ⟨fun z hz => ⟨_,h z hz⟩,?_⟩
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  exact zero.mono fun z hz => (h z hz).limUnder_eq

/-- The charge-dependent one-mark transfer after the full spatial
Wilson and Coulomb integrations. Every matrix-element limit exists
for nonzero displacement. -/
theorem selection_hop_at_mark (cV : ContinuousOn V (Ioc 0 1))
    {T s κ : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T) (hk : 0<κ) (b : CellBasis) (e : ℝ)
    (x : RadialL2) (f : ℝ→ℝ) (mf : Measurable f) {C : ℝ} (bf : ∀ r,f r∈Icc 0 C)
    (hx : ∀ᵐ r ∂radialMeasure,x r=((r^2*neutralProfile r*f r:ℝ):ℂ)) :
    (∀ z : Spatial,z≠0 → ∃ a,Tendsto (selectionSlice mV pV b κ T s e x z) atTop (𝓝 a)) ∧
    (∫ z : Spatial,limUnder atTop (selectionSlice mV pV b κ T s e x z)) =
      (↑(∫ y : NeutralHopSample T,selectionSlabWeight V f s y.1 * exp (-(e^2*cellTimedCost b (s,y)))
        ∂(neutralContinuousRadialLaw hT).prod (heatStepLaw κ)):ℂ) := by
  let w := @selectionSlabWeight T V f s
  have data := selection_slab_data (T:=T) V f mV pV mf bf
  have m : Measurable w := data.1.comp (f:=fun p => (s,p)) measurable_prodMk_left
  let F := fun z => ∫ p,w p * UV.OpticalPairVolume.weighted b κ e
    (UV.OpticalPairVolume.suffix hs p) z ∂neutralContinuousRadialLaw hT
  have res := from_limit (selectionSlice mV pV b κ T s e x) F
    (fun z hz => selection_slice_limit mV pV cV hT hs hk b e x f mf bf hx hz)
  exact ⟨res.1,res.2.trans (congrArg Complex.ofReal (mark_integral hT hs hk b e w m (data.2 s)))⟩

end UV.SeamAngular

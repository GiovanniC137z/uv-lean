import UV.NeutralFinishFK
import UV.TipFinishEndpoint
import UV.NeutralTipContinuousCharge

/-!
Integrate the radial transfer over all lifted displacements. Tonelli
control is obtained before changing the order of integration, using the
normalized heat density at the moving initial radius.
-/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter
open scoped ComplexInnerProductSpace ENNReal Topology Classical
open private UV.NeutralTipCharge.density from UV.NeutralTipChargeTail
open private UV.NeutralTipPair.heat_mass UV.NeutralTipPair.heat_nonneg from UV.NeutralTipPairEndpoint
open private UV.SeamResummed.after_cost_measurable UV.SeamResummed.after_cost_bounds
  from UV.NeutralTipLatticePath

private def cost {t : ℝ} (b : CellBasis) (p : RadialHistory t) (z : Spatial) :=
  neutralRadialOccupation (neutralCellGaussPotential b z) p

private theorem cost_measurable {t : ℝ} (ht : 0 < t) (b : CellBasis) :
    Measurable (Function.uncurry (@cost t b)) := by
  have ev : Continuous (fun q : RadialHistory t × ℝ => q.1.val q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let f := fun x : (RadialHistory t × Spatial) × ℝ =>
    latticeCoulomb (reciprocalCell b) (boxVolume b) (x.1.1.val x.2) x.1.2
  have m : Measurable f := (measurable_lattice_gauss_cost (reciprocalCell b) (boxVolume b)).comp
    (f:=fun x : (RadialHistory t × Spatial) × ℝ => (x.1.1.val x.2,x.1.2))
    ((ev.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  unfold Function.uncurry cost neutralRadialOccupation
  simp only [intervalIntegral.integral_of_le ht.le]
  exact (m.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 t))).measurable

private def weighted {t : ℝ} (b : CellBasis) (κ e : ℝ) (p : RadialHistory t) (z : Spatial) :=
  neutralEndpointWeight b κ e z (p.val 0) * exp (-(e^2*cost b p z))

private theorem weighted_measurable {t κ : ℝ} (ht : 0 < t) (hk : 0 < κ) (b : CellBasis) (e : ℝ) :
    Measurable (Function.uncurry (@weighted t b κ e)) := by
  have ev : Measurable (fun p : RadialHistory t => p.val 0) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  exact ((neutral_endpoint_measurable b hk e).comp ((ev.comp measurable_fst).prodMk
    measurable_snd)).mul ((cost_measurable ht b).const_mul (e^2)).neg.exp

private theorem weighted_point {t κ : ℝ} (ht : 0 < t) (hk : 0 < κ) (b : CellBasis) (e : ℝ)
    (p : RadialHistory t) (z : Spatial) :
    ‖weighted b κ e p z‖ ≤ heatDensity (κ*p.val 0) z := by
  have h := p.property 0 ⟨le_rfl,ht.le⟩
  have nn := UV.NeutralTipPair.heat_nonneg (mul_pos hk h) z
  have g : 0 ≤ cost b p z := by
    apply intervalIntegral.integral_nonneg ht.le
    intro s hs
    exact ((lattice_coulomb_bound (reciprocalCell b) (box_volume_pos b)).choose_spec.2
      (p.property s hs) z).2.1
  unfold weighted neutralEndpointWeight
  split
  · rw [norm_mul,norm_mul,Real.norm_of_nonneg nn,Real.norm_of_nonneg (exp_pos _).le,
        Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_right (mul_nonneg nn (exp_pos _).le)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg e) g)))).trans
      (mul_le_of_le_one_right nn (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (sq_nonneg e) (neutral_wilson_cost_nonneg ..)))))
  · simpa only [zero_mul,norm_zero] using nn

private theorem weighted_integrable {t κ : ℝ} (ht : 0 < t) (hk : 0 < κ)
    (b : CellBasis) (e : ℝ) (μ : Measure (RadialHistory t)) [IsProbabilityMeasure μ] :
    Integrable (Function.uncurry (weighted b κ e))
      (μ.prod volume) := by
  have m := weighted_measurable ht hk b e
  have h (p : RadialHistory t) := UV.NeutralTipPair.heat_mass
    (mul_pos hk (p.property 0 ⟨le_rfl,ht.le⟩))
  have i (p : RadialHistory t) : Integrable (weighted b κ e p) :=
    (h p).1.mono' (m.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall (weighted_point ht hk b e p))
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  refine ⟨.of_forall i,?_⟩
  apply Integrable.of_bound (C:=1) m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (integral_mono (i p).norm (h p).1 (weighted_point ht hk b e p)).trans_eq (h p).2

private theorem weighted_integral {t κ : ℝ} (ht : 0 < t) (hk : 0 < κ)
    (b : CellBasis) (e : ℝ) (p : RadialHistory t) (cap : p.val 0 ≤ 1) :
    (∫ z, weighted b κ e p z) =
      ∫ y,exp (-(e^2*cellTimedCost b (0,p,y))) ∂heatStepLaw κ := by
  have hr : p.val 0 ∈ Ioc (0:ℝ) 1 := ⟨p.property 0 ⟨le_rfl,ht.le⟩,cap⟩
  let f := fun z => exp (-(e^2*(neutralWilsonCost b z (p.val 0) + cost b p z)))
  have eq : (∫ z,weighted b κ e p z) = (∫ z,f z ∂heatStepLaw (κ*p.val 0)) := by
    rw [show heatStepLaw (κ*p.val 0) = volume.withDensity (fun z => ENNReal.ofReal (heatDensity (κ*p.val 0) z)) from rfl,integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun z => ENNReal.ofReal (heatDensity (κ*p.val 0) z)) from
        by unfold heatDensity UV.NeutralTipCharge.density; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    change weighted b κ e p z = (ENNReal.ofReal (heatDensity (κ*p.val 0) z)).toReal • f z
    rw [ENNReal.toReal_ofReal (UV.NeutralTipPair.heat_nonneg (mul_pos hk hr.1) z),
      smul_eq_mul,weighted,neutralEndpointWeight,if_pos hr,mul_assoc,←exp_add]
    dsimp [f]
    rw [mul_add,neg_add]
  rw [eq,heat_step_dilation hk hr.1]
  apply integral_congr_ae
  filter_upwards with y
  simp only [f,neutralWilsonCost,inv_smul_smul₀ (sqrt_pos.mpr hr.1).ne',cellTimedCost]
  rw [lattice_cost_after_interval _ _ _ (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.le⟩)]
  rfl


/-- The Fubini and dilation step is valid for any prepared law with
the same endpoint-weighted transfer. -/
theorem neutral_wilson_fibre_of_endpoint {t κ : ℝ} (ht : 0 < t) (hk : 0 < κ)
    (b : CellBasis) (e : ℝ) (μ : Measure (RadialHistory t)) [IsProbabilityMeasure μ]
    (wall : ∀ᵐ p ∂μ, p.val 0 ≤ 1)
    (fk : ∀ z : Spatial, z ≠ 0 →
      ⟪neutralPreparedMode,neutralCellCoulombHeat b z e t (neutralEndpointColumn b κ e z)⟫ =
        (exp (-(t*neutralFrequency^2)):ℂ) *
        ↑(∫ p,neutralEndpointWeight b κ e z (p.val 0) *
          exp (-(e^2*neutralRadialOccupation (neutralCellGaussPotential b z) p)) ∂μ)) :
    (∫ z : Spatial, ⟪neutralPreparedMode,neutralCellCoulombHeat b z e t
      (neutralEndpointColumn b κ e z)⟫) =
      (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ x,exp (-(e^2*cellTimedCost b (0,x)))
        ∂μ.prod (heatStepLaw κ)) := by
  letI := heat_step_probability hk
  have zero : ∀ᵐ z : Spatial ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Set.setOf_eq_eq_singleton] using (measure_singleton (μ:=volume) (0:Spatial))
  have m : Measurable (fun p : NeutralHopSample t => cellTimedCost b (0,p)) := by
    have mz := (lattice_heat_chord_measurable (reciprocalCell b) (boxVolume b)).comp (@measurable_timedHop t)
    exact (mz.add (UV.SeamResummed.after_cost_measurable ht.le (reciprocalCell b) (boxVolume b))).comp
      measurable_prodMk_left
  have i : Integrable (fun x => exp (-(e^2*cellTimedCost b (0,x))))
      (μ.prod (heatStepLaw κ)) := by
    apply Integrable.of_bound (C:=1) (m.const_mul (e^2)).neg.exp.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    have nn : 0 ≤ cellTimedCost b (0,x) := add_nonneg
      (lattice_heat_chord_nonneg _ (box_volume_pos b) _ _)
      ((UV.SeamResummed.after_cost_bounds ht.le (reciprocalCell b)
        (box_volume_pos b)).choose_spec (0,x)).1
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) nn))
  have main : (∫ z : Spatial, ⟪neutralPreparedMode,neutralCellCoulombHeat b z e t
      (neutralEndpointColumn b κ e z)⟫) =
      (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ z,∫ p,weighted b κ e p z ∂μ) := by
    rw [←integral_complex_ofReal,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [zero] with z hz
    exact fk z hz
  rw [main,←integral_integral_swap (weighted_integrable ht hk b e μ),integral_prod _ i]
  congr 2
  apply integral_congr_ae
  filter_upwards [wall] with p hp
  exact weighted_integral ht hk b e p hp

/-- The fixed-duration one-hop readout in the radial Hamiltonian fibres.
The Wilson expectation and the spatial heat density multiply the initial
radial mode, while the full Coulomb potential evolves up to time t. -/
theorem neutral_wilson_fibre_transfer {t κ : ℝ} (ht : 0 < t) (hk : 0 < κ)
    (b : CellBasis) (e : ℝ) :
    (∫ z : Spatial, ⟪neutralPreparedMode,neutralCellCoulombHeat b z e t
      (neutralEndpointColumn b κ e z)⟫) =
      (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ x,exp (-(e^2*cellTimedCost b (0,x)))
        ∂(neutralContinuousRadialLaw ht).prod (heatStepLaw κ)) := by
  letI := neutral_continuous_radial_probability ht
  apply neutral_wilson_fibre_of_endpoint ht hk b e _
    ((neutral_continuous_radial_wall ht).mono fun _ h => h 0 ⟨le_rfl,ht.le⟩)
  intro z hz
  obtain ⟨_,cap⟩ := neutral_endpoint_bound b hk e hz
  have mf : Measurable (neutralEndpointWeight b κ e z) :=
    (neutral_endpoint_measurable b hk e).comp measurable_prodMk_right
  exact neutral_cell_radial_fk ht b z e _ mf cap _ (neutral_endpoint_column_ae b hk e hz)

end UV.OpticalPairVolume

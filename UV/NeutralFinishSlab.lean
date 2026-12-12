import UV.NeutralFinishWindow
import UV.TipFinishFibre

/-! The full single-hop pair channel evaluated in the initial slab. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter
open scoped ComplexInnerProductSpace ENNReal Topology Classical
open private UV.NeutralTipCharge.density UV.NeutralTipCharge.heatMass
  UV.NeutralTipCharge.heatMass_pos from UV.NeutralTipChargeTail
open private UV.NeutralTipPair.heat_mass_dilation from UV.NeutralTipGroundHop
open private UV.SeamResummed.after_cost_measurable from UV.NeutralTipLatticePath
open private weighted_measurable weighted cost from UV.TipFinishFibre

private theorem transverse_continuous (b : CellBasis) (z : Spatial) :
    ContinuousOn (neutralWilsonCost b z) (Ioc 0 1) := by
  let A := reciprocalCell b
  let w := fun k r => latticeTransverseMode A r z k
  have c (k) : Continuous (w k) := by
    unfold w latticeTransverseMode latticeWeight
    split <;> fun_prop
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bound⟩ := lattice_variance_comparison A (box_volume_pos b)
  suffices q : ContinuousOn (fun r => latticeVariance A (boxVolume b) r z / 2) (Ioc (0:ℝ) 1) from
    q.congr (fun _ hr => neutral_wilson_cost_eq b z hr)
  intro r hr
  let ε := r/2
  have he : 0<ε := half_pos hr.1
  have up : ContinuousOn (fun r => ∑' k,w k r) (Ici ε) := by
    apply continuousOn_tsum (fun k => (c k).continuousOn) (bound he z).1
    intro k s hs
    rw [Real.norm_of_nonneg (UV.NeutralTipMaxwell.lattice_transverse_nonneg A _ z k)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold latticeWeight
    split
    · exact le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (norm_nonneg _))
  exact (((up.continuousAt (Ici_mem_nhds (half_lt_self hr.1))).div_const _).div_const _).continuousWithinAt

theorem neutral_endpoint_continuous (b : CellBasis) {κ : ℝ} (hk : 0<κ) (e : ℝ) (z : Spatial) :
    ContinuousOn (neutralEndpointWeight b κ e z) (Ioc 0 1) := by
  have c : ContinuousOn (fun r => UV.NeutralTipCharge.density (κ*r) z /
      ((sqrt r)^3*UV.NeutralTipCharge.heatMass κ)) (Ioc (0:ℝ) 1) := by
    unfold UV.NeutralTipCharge.density
    apply ContinuousOn.div
    · apply Real.continuous_exp.comp_continuousOn
      apply ContinuousOn.neg
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro r hr
      have := hr.1
      positivity
    · fun_prop
    intro r hr
    have := hr.1
    have := UV.NeutralTipCharge.heatMass_pos hk
    positivity
  have cf : ContinuousOn (fun r => exp (-(e^2*neutralWilsonCost b z r))) (Ioc (0:ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (transverse_continuous b z)).neg
  refine (c.mul cf).congr ?_
  intro r hr
  rw [neutralEndpointWeight,if_pos hr,heatDensity,UV.NeutralTipPair.heat_mass_dilation hk hr.1]

private def suffix {T s : ℝ} (hs : s∈Ioo 0 T) (p : RadialHistory T) : RadialHistory (T-s) :=
  ⟨p.val.comp ⟨fun t => s+t,continuous_const.add continuous_id⟩,
    fun _ h => p.property _ ⟨add_nonneg hs.1.le h.1,by dsimp;linarith [h.2]⟩⟩

private theorem suffix_at_zero {T s : ℝ} (hs : s∈Ioo 0 T) (p : RadialHistory T) :
    (suffix hs p).val 0=p.val s := by
  change p.val (s+0)=_
  rw [add_zero]

private theorem suffix_integral {T s : ℝ} (hs : s∈Ioo 0 T) (p : RadialHistory T) (f : ℝ→ℝ) :
    (∫ t in (0:ℝ)..T-s, f ((suffix hs p).val t))=∫ t in s..T,f (p.val t) := by
  change (∫ t in (0:ℝ)..T-s, (fun x => f (p.val x)) (s+t))=_
  rw [intervalIntegral.integral_comp_add_left (fun x => f (p.val x)) s,add_zero,add_sub_cancel]

private theorem suffix_cost {T s : ℝ} (hs : s∈Ioo 0 T) (b : CellBasis) (p : NeutralHopSample T) :
    cellTimedCost b (0,suffix hs p.1,p.2) = cellTimedCost b (s,p) := by
  have pos := (sub_pos.mpr hs.2).le
  simp only [cellTimedCost,lattice_cost_after_interval _ _ (0,suffix hs p.1,p.2)
    (show (0:ℝ)∈Icc 0 (T-s) from ⟨le_rfl,pos⟩),lattice_cost_after_interval _ _ (s,p) ⟨hs.1.le,hs.2.le⟩,
    timedHop,suffix_at_zero]
  exact congrArg (_+·) (suffix_integral hs p.1
    (fun r => latticeCoulomb (reciprocalCell b) (boxVolume b) r (sqrt (p.1.val s) • p.2)))

/-- Integration over the physical spatial displacement gives the exact
marked transfer on the common slab. The separation sampled at the hop
appears without further rescaling throughout the Coulomb propagation. -/
theorem neutral_cell_hopped_slab {T s κ : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T) (hk : 0<κ)
    (b : CellBasis) (e : ℝ) :
    (∫ z : Spatial, ⟪neutralPreparedMode,neutralCellCoulombHeat b z e (T-s)
      (neutralEndpointColumn b κ e z)⟫) =
      (exp (-((T-s)*neutralFrequency^2)):ℂ) *
      ↑(∫ x,exp (-(e^2*cellTimedCost b (s,x)))
        ∂(neutralContinuousRadialLaw hT).prod (heatStepLaw κ)) := by
  let μ := neutralContinuousRadialLaw hT
  let ν := μ.map (suffix hs)
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  have ms : Measurable (suffix hs) := by
    have c : Continuous (suffix hs) := by
      apply Continuous.subtype_mk
      exact (ContinuousMap.continuous_precomp (Z:=ℝ)
        (⟨fun t => s+t,continuous_const.add continuous_id⟩ : C(ℝ,ℝ))).comp continuous_subtype_val
    exact c.measurable
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map ms.aemeasurable
  have wall : ∀ᵐ p ∂ν,p.val 0≤1 := by
    apply (ae_map_iff ms.aemeasurable
      (measurableSet_le ((continuous_eval_const _).comp continuous_subtype_val).measurable measurable_const)).mpr
    filter_upwards [neutral_continuous_radial_wall hT] with p hp
    change (suffix hs p).val 0≤1
    rw [suffix_at_zero]
    exact hp s ⟨hs.1.le,hs.2.le⟩
  have pos := sub_pos.mpr hs.2
  have eq : (∫ x,exp (-(e^2*cellTimedCost b (0,x))) ∂ν.prod (heatStepLaw κ)) =
      (∫ x,exp (-(e^2*cellTimedCost b (s,x))) ∂μ.prod (heatStepLaw κ)) := by
    have mz := (lattice_heat_chord_measurable (reciprocalCell b) (boxVolume b)).comp (@measurable_timedHop (T-s))
    have m : Measurable (fun p : NeutralHopSample (T-s) => cellTimedCost b (0,p)) :=
      (mz.add (UV.SeamResummed.after_cost_measurable pos.le (reciprocalCell b) (boxVolume b))).comp measurable_prodMk_left
    have law : ν.prod (heatStepLaw κ) =
        (μ.prod (heatStepLaw κ)).map (Prod.map (suffix hs) id) := by
      rw [←Measure.map_prod_map _ _ ms measurable_id,Measure.map_id]
    rw [law,integral_map (ms.prodMap measurable_id).aemeasurable (m.const_mul (e^2)).neg.exp.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun p => congrArg (fun a => exp (-(e^2*a))) (suffix_cost hs b p)
  rw [←eq]
  apply neutral_wilson_fibre_of_endpoint pos hk b e ν wall
  intro z hz
  obtain ⟨_,cap⟩ := neutral_endpoint_bound b hk e hz
  have mf : Measurable (neutralEndpointWeight b κ e z) :=
    (neutral_endpoint_measurable b hk e).comp measurable_prodMk_right
  have fw : Measurable (fun p : RadialHistory (T-s) => weighted b κ e p z) :=
    (weighted_measurable pos hk b e).comp measurable_prodMk_right
  unfold ν
  erw [integral_map ms.aemeasurable fw.aestronglyMeasurable,
    neutral_cell_radial_suffix_fk hT hs b z e _ mf (neutral_endpoint_continuous b hk e z)
      cap _ (neutral_endpoint_column_ae b hk e hz)]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    dsimp only [weighted,cost,neutralRadialOccupation]
    rw [suffix_at_zero,suffix_integral hs p (neutralCellGaussPotential b z)]

end UV.OpticalPairVolume

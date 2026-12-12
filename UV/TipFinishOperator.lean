import UV.TipFinishJoint
import UV.NeutralFinishWindow

/-!
Identification of the stationary Wilson–Coulomb matrix element using
the law on the initial segment of a longer stationary history.
-/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter
open scoped ComplexInnerProductSpace ENNReal Topology
open UV.SeamResummed.DurationSample
open private weighted weighted_measurable from UV.TipFinishFibre
open private UV.SeamResummed.DurationSample.stamp from UV.TipFinishSample
open private UV.SeamResummed.after_cost_measurable from UV.NeutralTipLatticePath

private theorem prefix_m {T t : ℝ} (le : t ≤ T) : Measurable (neutralRadialPrefix le) := by
  have c : Continuous (neutralRadialPrefix le) :=
    continuous_subtype_val.subtype_mk _
  exact c.measurable

/-- The only time-window input needed in the stationary reduction.
The interval endpoint factor is the explicit spatial heat density
multiplied by the Wilson vacuum expectation. -/
def PrefixPairReadout (b : CellBasis) (κ e : ℝ) : Prop :=
  ∀ {T t : ℝ} (hT : 0 < T) (_ : 0 < t) (le : t ≤ T) (z : Spatial), z ≠ 0 →
    wilsonFibre b κ e t z = (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ p,neutralEndpointWeight b κ e z (p.val 0) *
        exp (-(e^2*neutralRadialOccupation (neutralCellGaussPotential b z)
          (neutralRadialPrefix le p))) ∂neutralContinuousRadialLaw hT)

theorem wilson_prefix_transfer {T t κ : ℝ} (hT : 0 < T) (ht : 0 < t) (le : t ≤ T)
    (hk : 0 < κ) (b : CellBasis) (e : ℝ) (fk : PrefixPairReadout b κ e) :
    (∫ z,wilsonFibre b κ e t z) = (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ p,exp (-(e^2*cellTimedCost b (0,neutralRadialPrefix le p.1,p.2)))
        ∂(neutralContinuousRadialLaw hT).prod (heatStepLaw κ)) := by
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  let μ := (neutralContinuousRadialLaw hT).map (neutralRadialPrefix le)
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (prefix_m le).aemeasurable
  have wall : ∀ᵐ p ∂μ, p.val 0 ≤ 1 := by
    have m : Measurable (fun p : RadialHistory t => p.val 0) :=
      ((continuous_eval_const _).comp continuous_subtype_val).measurable
    exact (ae_map_iff (prefix_m le).aemeasurable (measurableSet_le m measurable_const)).mpr
      ((neutral_continuous_radial_wall hT).mono fun _ h => h 0 ⟨le_rfl,hT.le⟩)
  have f (z : Spatial) (hz : z ≠ 0) : wilsonFibre b κ e t z =
      (exp (-(t*neutralFrequency^2)):ℂ) * ↑(∫ p,weighted b κ e p z ∂μ) := by
    have m : Measurable (fun p : RadialHistory t => weighted b κ e p z) :=
      (weighted_measurable ht hk b e).comp measurable_prodMk_right
    unfold μ
    rw [integral_map (prefix_m le).aemeasurable m.aestronglyMeasurable]
    exact fk hT ht le z hz
  have h := neutral_wilson_fibre_of_endpoint ht hk b e μ wall f
  have m : Measurable (fun p : NeutralHopSample t => cellTimedCost b (0,p)) := by
    have mz := (lattice_heat_chord_measurable (reciprocalCell b) (boxVolume b)).comp (@measurable_timedHop t)
    exact (mz.add (UV.SeamResummed.after_cost_measurable ht.le (reciprocalCell b) (boxVolume b))).comp
      measurable_prodMk_left
  unfold μ at h
  rw [←Measure.map_id (μ:=heatStepLaw κ),
    Measure.map_prod_map _ _ (prefix_m le) measurable_id,
    integral_map ((prefix_m le).prodMap measurable_id).aemeasurable
      (m.const_mul (e^2)).neg.exp.aestronglyMeasurable] at h
  exact h

/-- A cubic cell with the exact momentum and volume normalization. -/
def CubicReadout (b : CellBasis) (d : ℝ) : Prop :=
  ∀ {T s : ℝ}, s ∈ Icc 0 T → ∀ p : NeutralHopSample T,
    cellTimedCost b (s,p) = timedPhysicalCost d (s,p)

theorem prefix_pair_readout {κ : ℝ} (hk : 0 < κ) (b : CellBasis) (e : ℝ) :
    PrefixPairReadout b κ e := by
  intro T t hT ht le z hz
  obtain ⟨_,cap⟩ := neutral_endpoint_bound b hk e hz
  have mf : Measurable (neutralEndpointWeight b κ e z) :=
    (neutral_endpoint_measurable b hk e).comp measurable_prodMk_right
  exact neutral_cell_radial_window_fk hT ht le b z e _ mf cap _ (neutral_endpoint_column_ae b hk e hz)

private theorem cost_eq {t d : ℝ} (ht : 0 < t) (le : t ≤ horizon ⌊t⌋₊)
    (b : CellBasis) (hc : CubicReadout b d) (x : Samples) :
    cellTimedCost b (0,neutralRadialPrefix le (x ⌊t⌋₊).1,(x ⌊t⌋₊).2) =
      DurationSample.cost d (t,x) := by
  rw [hc (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.le⟩),timedPhysicalCost,
    coulomb_after_eq_interval (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.le⟩)]
  simp only [DurationSample.cost,gauss,Function.comp_apply,UV.SeamResummed.DurationSample.stamp,
    max_eq_right ht.le,stationaryGauss,displacement,initial,radius,mark,timedHop,neutralRadialPrefix]

private theorem sample_average {κ : ℝ} (hk : 0 < κ) (j : ℕ)
    (f : NeutralHopSample (horizon j) → ℝ) (mf : Measurable f) :
    (∫ p,f p ∂(neutralContinuousRadialLaw (horizon_pos j)).prod (heatStepLaw κ)) =
      ∫ x,f (x j) ∂sampleLaw hk := by
  rw [←slab_law hk j]
  exact integral_map (show Measurable (fun x : Samples => x j) from measurable_pi_apply j).aemeasurable
    mf.aestronglyMeasurable

private theorem meas_prefix_cost {T t : ℝ} (ht : 0 < t) (le : t ≤ T) (b : CellBasis) (e : ℝ) :
    Measurable (fun p : NeutralHopSample T =>
      exp (-(e^2*cellTimedCost b (0,neutralRadialPrefix le p.1,p.2)))) := by
  have mz := (lattice_heat_chord_measurable (reciprocalCell b) (boxVolume b)).comp (@measurable_timedHop t)
  have m : Measurable (@cellTimedCost t b) :=
    mz.add (UV.SeamResummed.after_cost_measurable ht.le (reciprocalCell b) (boxVolume b))
  have f : Measurable (fun p : NeutralHopSample T => ((0:ℝ),neutralRadialPrefix le p.1,p.2)) :=
    measurable_const.prodMk (((prefix_m le).comp measurable_fst).prodMk measurable_snd)
  exact ((m.comp f).const_mul (e^2)).neg.exp

theorem wilson_duration_sample {t d κ : ℝ} (ht : 0 < t) (hk : 0 < κ)
    (b : CellBasis) (hc : CubicReadout b d) (e : ℝ) (fk : PrefixPairReadout b κ e) :
    (∫ z,wilsonFibre b κ e t z) = (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ x,exp (-(e^2*DurationSample.cost d (t,x))) ∂sampleLaw hk) := by
  let j := ⌊t⌋₊
  have le : t ≤ horizon j := (Nat.lt_floor_add_one t).le
  have h := wilson_prefix_transfer (horizon_pos j) ht le hk b e fk
  have law := sample_average hk j _ (meas_prefix_cost ht le b e)
  have eq : (fun x : Samples => exp (-(e^2*cellTimedCost b
      (0,neutralRadialPrefix le (x j).1,(x j).2)))) =
      (fun x => exp (-(e^2*DurationSample.cost d (t,x)))) := by
    funext x
    rw [cost_eq ht le b hc]
  rw [eq] at law
  rw [h,law]

theorem stationary_fibre_response {d κ m : ℝ} (_hm : 0 < m) (hk : 0 < κ)
    (b : CellBasis) (hc : CubicReadout b d) (e : ℝ) (fk : PrefixPairReadout b κ e) :
    (∫ t in Ioi 0,(exp (pairShift m*t):ℂ)*∫ z,wilsonFibre b κ e t z) =
      (stationaryHopIntegral (sampleLaw hk) m (DurationSample.cost d) (e^2) : ℂ) := by
  rw [stationaryHopIntegral,←integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [wilson_duration_sample ht hk b hc e fk,←mul_assoc,←Complex.ofReal_mul,
    ←exp_add,show pairShift m*t + -(t*neutralFrequency^2) = -(2*m*t) by unfold pairShift; ring,
    Complex.ofReal_mul]

end UV.OpticalPairVolume

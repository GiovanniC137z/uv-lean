import UV.TipFinishFibre
import UV.TipFinishTransfer
import UV.NeutralTipDurationBudget
import Mathlib.Probability.ProductMeasure

/-!
A measurable mixture for a duration-dependent slab observable.
For duration t select the slab of length floor(t)+1.  Only [0,t] on
that slab enters the readout.  Using a countable product removes any
measurability requirement on the choice of a continuous path law as a
function of a real-valued horizon. No mixed-duration statistic is used.
-/
noncomputable section
namespace UV.SeamResummed.DurationSample
open MeasureTheory ProbabilityTheory Set Filter Real UV.OpticalPairVolume UV.NeutralTipCharge
open UV.NeutralTipMaxwell UV.SectorPlane
open scoped Topology ENNReal

def horizon (j : ℕ) := (j:ℝ)+1
theorem horizon_pos (j : ℕ) : 0 < horizon j := by unfold horizon; positivity

abbrev Samples := (j : ℕ) → NeutralHopSample (horizon j)

variable {κ : ℝ}
private def slab (κ : ℝ) (j : ℕ) :=
  (neutralContinuousRadialLaw (horizon_pos j)).prod (heatStepLaw κ)

private theorem slab_prob (hk : 0 < κ) (j : ℕ) : IsProbabilityMeasure (slab κ j) := by
  letI := neutral_continuous_radial_probability (horizon_pos j)
  letI := heat_step_probability hk
  unfold slab
  infer_instance

def sampleLaw (hk : 0 < κ) : Measure Samples :=
  letI := slab_prob hk
  Measure.infinitePi (slab κ)

instance sample_prob (hk : 0 < κ) : IsProbabilityMeasure (sampleLaw hk) := by
  unfold sampleLaw
  infer_instance

theorem slab_law (hk : 0 < κ) (j : ℕ) :
    (sampleLaw hk).map (fun x => x j) =
      (neutralContinuousRadialLaw (horizon_pos j)).prod (heatStepLaw κ) := by
  letI := slab_prob hk
  exact (measurePreserving_eval_infinitePi (slab κ) j).map_eq

theorem radius_law (hk : 0 < κ) (j : ℕ) :
    (sampleLaw hk).map (fun x => (x j).1) = neutralContinuousRadialLaw (horizon_pos j) := by
  letI := heat_step_probability hk
  change (sampleLaw hk).map (Prod.fst ∘ (fun x : Samples => x j)) = _
  rw [←Measure.map_map measurable_fst (measurable_pi_apply _),slab_law,Measure.map_fst_prod,
    measure_univ,one_smul]

def radius (p : ℝ × Samples) : C(ℝ,ℝ) := (p.2 ⌊p.1⌋₊).1.val
def mark (p : ℝ × Samples) : HeatStepSpace := (p.2 ⌊p.1⌋₊).2
def initial (p : ℝ × Samples) := (radius p 0,mark p)

theorem mr : Measurable radius := by
  let F := fun p : Samples × ℕ => (p.1 p.2).1.val
  have h : Measurable F := measurable_from_prod_countable_left (fun j =>
    (show Continuous (fun p : RadialHistory (horizon j) => p.val) from continuous_subtype_val).measurable.comp
      (measurable_fst.comp (show Measurable (fun x : Samples => x j) from measurable_pi_apply j)))
  exact h.comp (measurable_snd.prodMk measurable_fst.nat_floor)

theorem mm : Measurable mark := by
  let F := fun p : Samples × ℕ => (p.1 p.2).2
  have h : Measurable F := measurable_from_prod_countable_left (fun j =>
    measurable_snd.comp (show Measurable (fun x : Samples => x j) from measurable_pi_apply j))
  exact h.comp (measurable_snd.prodMk measurable_fst.nat_floor)

theorem mi : Measurable initial :=
  ((continuous_eval_const _).measurable.comp mr).prodMk mm

theorem initial_law (hk : 0 < κ) {m : ℝ} (hm : 0 < m) :
    ((stationaryDuration m).prod (sampleLaw hk)).map initial =
      (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ) := by
  letI := stationary_duration_probability hm
  letI := heat_step_probability hk
  rw [←Measure.compProd_const]
  apply marked_common_marginal _ _ _ mi
  apply ae_of_all
  intro t
  let j := ⌊t⌋₊
  letI := neutral_continuous_radial_probability (horizon_pos j)
  have h : Measurable (fun p : RadialHistory (horizon j) => p.val 0) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  change (sampleLaw hk).map ((Prod.map (fun p : RadialHistory (horizon j) => p.val 0) id) ∘
    (fun x : Samples => x j)) = _
  rw [←Measure.map_map (h.prodMap measurable_id) (measurable_pi_apply _),slab_law,
    ←Measure.map_prod_map _ _ h measurable_id,Measure.map_id,
    neutral_continuous_radial_marginal]

def displacement : ((ℝ × Samples) × ℝ) → Spatial :=
  (fun q => sqrt (radius q 0) • mark q) ∘ Prod.fst

theorem displacement_measurable : Measurable displacement := by
  have m : Measurable (fun p : ℝ × Samples => radius p 0) :=
    (continuous_eval_const _).measurable.comp mr
  exact (m.sqrt.smul mm).comp measurable_fst

private def stamp (p : ℝ × Samples) := (max 0 p.1,p)
private theorem stamp_m : Measurable stamp := (measurable_const.max measurable_fst).prodMk measurable_id

def gauss (d : ℝ) : ℝ × Samples → ℝ :=
  (fun q : ℝ × (ℝ × Samples) =>
    stationaryGauss (fun _ => d) ((2*π/d)^3) radius displacement q.1 q.2) ∘ stamp

def cost (d : ℝ) (p : ℝ × Samples) := cubicChord d (initial p) + gauss d p

theorem measurable_gauss (d : ℝ) : Measurable (gauss d) :=
  (measurable_stationary_gauss (fun _ => d) ((2*π/d)^3) radius displacement mr
    displacement_measurable).comp stamp_m

theorem measurable_cost {d : ℝ} (hd : 0 < d) : Measurable (cost d) :=
  ((heat_chord_measurable hd (by positivity : 0 < (2*π/d)^3)).comp mi).add (measurable_gauss d)

def clockFactor (d : ℝ) := 26/((2*π/d)^3*d^3)

theorem gauss_bound {d : ℝ} (hd : 0 < d) (p : ℝ × Samples) :
    0 ≤ gauss d p ∧ gauss d p ≤ coulombClock (clockFactor d) (p.2 ⌊p.1⌋₊).1 := by
  let T := horizon ⌊p.1⌋₊
  let hT : 0 < T := horizon_pos _
  let s := max 0 p.1
  have hs : 0 ≤ s := le_max_left _ _
  have small : s ≤ T := max_le hT.le (Nat.lt_floor_add_one p.1).le
  let q : RadialHistory s := ⟨radius p,fun t ht =>
    (p.2 ⌊p.1⌋₊).1.property t ⟨ht.1,ht.2.trans small⟩⟩
  let z := fun _ : ℝ => sqrt (radius p 0) • mark p
  have h := coulomb_after_clock hs hd (fun _ => le_rfl)
    (show 0 < (2*π/d)^3 by positivity) 0 q z measurable_const
  rw [coulomb_after_eq_interval (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩)] at h
  refine ⟨h.1,h.2.trans ?_⟩
  let f := fun t => clockFactor d*(1+(radius p t)⁻¹)
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < radius p t := (p.2 ⌊p.1⌋₊).1.property t ht
  have hi : IntervalIntegrable f volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT.le
      (continuousOn_const.mul (continuousOn_const.add ((radius p).continuous.continuousOn.inv₀
        (fun t ht => (hp t ht).ne'))))
  apply intervalIntegral.integral_mono_interval le_rfl hs small _ hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have pos := hp t ⟨ht.1.le,ht.2⟩
  change 0 ≤ f t
  unfold f clockFactor
  positivity

theorem gauss_moment {m d : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ) :
    Integrable (fun p => gauss d p^11) ((stationaryDuration m).prod (sampleLaw hk)) := by
  let C := clockFactor d
  let B := (Nat.factorial 11:ℝ)*(exp (neutralFrequency^2+C+C^2/8)+1)
  have bp : 0 ≤ B := by unfold B; positivity
  have fibre (t : ℝ) := neutral_duration_gauss_moments (horizon_pos ⌊t⌋₊) C 11 (sampleLaw hk)
    (fun x => (x ⌊t⌋₊).1) (measurable_fst.comp (measurable_pi_apply _)) (radius_law hk _)
    (fun x => gauss d (t,x)) ((measurable_gauss d).comp measurable_prodMk_left)
    (.of_forall fun _ => (gauss_bound hd _).1) (.of_forall fun _ => (gauss_bound hd _).2)
  have mg := (measurable_gauss d).pow_const 11
  apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
  refine ⟨.of_forall (fun t => (fibre t).1),?_⟩
  apply ((stationary_duration_polynomial hm).mul_const (2^11*B)).mono'
    mg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [stationary_duration_support m] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have small : 1+horizon ⌊t⌋₊ ≤ 2*(1+t) := by unfold horizon; linarith [Nat.floor_le ht]
  calc
    _ = ∫ x,gauss d (t,x)^11 ∂sampleLaw hk := integral_congr_ae (.of_forall fun x =>
      Real.norm_of_nonneg (pow_nonneg (gauss_bound hd _).1 _))
    _ ≤ _ := (fibre t).2
    _ = (1+horizon ⌊t⌋₊)^11*B := by unfold B; ring
    _ ≤ (2*(1+t))^11*B := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg zero_le_one (horizon_pos _).le) small _) bp
    _ = _ := by ring

end UV.SeamResummed.DurationSample

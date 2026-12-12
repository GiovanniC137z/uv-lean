import UV.ClosedFinishModel

/-! Measurability and positivity of the full spacetime mode
contraction and Coulomb energy, and the exact reverse-lift bound. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

open private complexLift from UV.SwitchedPhotonCurrent
open private mode_nonneg from UV.NeutralTipCoulombModes

private theorem current_measurable {X : Type*} [MeasurableSpace X] (p : Spatial)
    {x z : X→Spatial} {r t ν : X→ℝ} (mx : Measurable x) (mz : Measurable z)
    (mr : Measurable r) (mt : Measurable t) (mn : Measurable ν) :
    Measurable (fun q => chordCurrent p (x q) (z q) (r q) (t q) (ν q)) := by
  have s : Continuous segment := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry];fun_prop
  have c : Continuous complexLift := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i => Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)
  unfold chordCurrent twoBandDisplacementWave transverse
  fun_prop

variable {T : ℝ}

private theorem photon_cost (d : ℝ) (hd : 0<d) :
    Measurable (@returnPhoton T d) ∧ ∀ q:ReturnHistory T,0≤returnPhoton d q := by
  let f (k) (q:ReturnHistory T) := (∫ ν,pairCurrentSpectrum (fun _ => d) (firstR q) (lastR q) 0
    (q.1.1.2-q.1.1.1) q.2.2.1 (firstLift q) (lastLift d q) k ν)/(2*π)
  have nn (k) (q:ReturnHistory T) : 0≤f k q :=
    (pair_frequency_bound hd _ _ _ _ _ _ _ k).2.1
  have m (k) : Measurable (f k) := by
    have h : Measurable (fun p: ReturnHistory T × ℝ =>
      let q := p.1
      pairCurrentSpectrum (fun _ => d) (firstR q) (lastR q) 0
        (q.1.1.2-q.1.1.1) q.2.2.1 (firstLift q) (lastLift d q) k p.2) := by
      dsimp only [pairCurrentSpectrum]
      split
      · exact measurable_const
      · apply Measurable.mul _ (by fun_prop)
        apply Measurable.pow_const
        apply Measurable.norm
        apply Measurable.add <;> apply current_measurable <;> fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable.div_const _
  refine ⟨?_,fun q => div_nonneg (tsum_nonneg (fun k => nn k q)) (by positivity)⟩
  apply Measurable.div_const
  convert (Measurable.ennreal_tsum (fun k => (m k).ennreal_ofReal)).ennreal_toReal using 1
  funext q
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (nn k q)).symm

theorem gauss_nonneg {d : ℝ} (hd : 0<d) (q:ReturnHistory T) : 0≤returnGauss d q :=
  integral_nonneg fun t => div_nonneg (tsum_nonneg (mode_nonneg _ _ _)) (by positivity)

theorem return_cost_data {d : ℝ} (hd : 0<d) :
    Measurable (@returnCost T d) ∧ ∀ q:ReturnHistory T,0≤returnCost d q := by
  obtain ⟨mp,np⟩ := photon_cost (T:=T) d hd
  refine ⟨mp.add ?_,fun q => add_nonneg (np q) (gauss_nonneg hd q)⟩
  have ev : Continuous (fun p:ReturnHistory T × ℝ => p.1.1.2.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst.fst.snd).prodMk continuous_snd)
  have m := (measurable_coulomb_energy (fun _ => d) ((2*π/d)^3)).comp
    (ev.measurable.prodMk (firstLift_continuous.measurable.comp measurable_fst))
  have ms : MeasurableSet {p:ReturnHistory T × ℝ | p.2∈Ioc p.1.1.1.1 p.1.1.1.2} :=
    (measurableSet_lt measurable_fst.fst.fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst.fst.snd)
  have mi := (m.indicator ms).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ))
  convert mi.measurable using 1
  funext q
  exact (integral_indicator (μ:=volume) (s:=Ioc q.1.1.1 q.1.1.2)
    (f:=fun t => coulombEnergy (fun _ => d) ((2*π/d)^3) (q.1.2.val t) (firstLift q)) measurableSet_Ioc).symm

theorem return_cost_floor {d v : ℝ} (hd : 0<d) (hv : 0<v) (q:ReturnHistory T)
    (zero : q.2.1=0) (ht : q.1.1.1≤q.1.1.2) (early : firstR q∈Ioc (0:ℝ) 1)
    (late : lastR q∈Icc v 1) :
    endpointFloor d v (firstR q) q.2.2.2 ≤ returnCost d q := by
  have hl : lastLift d q = -(firstLift q) := by
    rw [lastLift,zero,show orderedHopLattice (2*π/d) 0=0 by ext; simp [orderedHopLattice],zero_sub]
  have hu := hv.trans_le late.1
  have eq : returnPhoton d q = returnHalfVariance d (firstR q) (lastR q)
      (q.1.1.2-q.1.1.1) (firstLift q) := by
    simp only [returnPhoton,hl,reversed_pair_spectrum]
    exact (frequency_sum_half_variance hd early.1 hu (sub_nonneg.mpr ht) _).2
  refine le_trans ?_ (le_add_of_nonneg_right (gauss_nonneg hd q))
  rw [eq]
  obtain ⟨nn,lo⟩ := fourier_variance_bounds hd early.1 hu (sub_nonneg.mpr ht) (firstLift q)
  apply max_le nn
  rw [heatChord,if_pos early]
  exact le_trans (div_le_div_of_nonneg_right
    (sub_le_sub_left (reverse_chord_estimate hd hv q.2.2.2 _ early.1.le _ late) _) (by norm_num)) lo

end UV.ClosedReturn

import UV.NeutralTipLatticeMoments
import UV.NeutralTipDivergentMoment
import UV.NeutralTipTimeAverage

/-! The tenth-moment obstruction on a general lattice with the full
post-hop Coulomb energy on the same marked radial history. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory ProbabilityTheory Filter Set Real UV.SectorPlane UV.NeutralTipMaxwell UV.NeutralTipCharge UV.OpticalPairVolume
open scoped Topology ENNReal

theorem measurable_lattice_gauss_cost (A : ReciprocalCoordinates) (V : ℝ) :
    Measurable (fun p : ℝ×Spatial => latticeCoulomb A V p.1 p.2) := by
  unfold latticeCoulomb
  apply Measurable.div_const
  have nn (p : ℝ×Spatial) (k : OrderedHopWinding) : 0≤latticeCoulombMode A p.1 p.2 k :=
    mul_nonneg (lattice_weight_nonneg ..) (sub_nonneg.mpr (cos_le_one _))
  have mode (k : OrderedHopWinding) : Measurable (fun p : ℝ×Spatial => latticeCoulombMode A p.1 p.2 k) := by
    by_cases h : k=0
    · simp only [latticeCoulombMode,latticeWeight,if_pos h,zero_mul]
      exact measurable_const
    · simp only [latticeCoulombMode,latticeWeight,if_neg h]; fun_prop
  convert (Measurable.ennreal_tsum (fun k => (mode k).ennreal_ofReal)).ennreal_toReal using 1
  funext p
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (nn p k)).symm

def latticeCostAfter {T : ℝ} (A : ReciprocalCoordinates) (V : ℝ) (p : ℝ × NeutralHopSample T) :=
  ∫ t in (0:ℝ)..T, if p.1 < t then
    latticeCoulomb A V (p.2.1.val t) (sqrt (timedHop p).1 • (timedHop p).2) else 0

/-- The separation sampled at the hop is fixed during the whole
subsequent Coulomb propagation. -/
theorem lattice_cost_after_interval {T : ℝ} (A : ReciprocalCoordinates) (V : ℝ)
    (p : ℝ×NeutralHopSample T) (hs : p.1∈Icc 0 T) :
    latticeCostAfter A V p =
      ∫ t in p.1..T,latticeCoulomb A V (p.2.1.val t) (sqrt (timedHop p).1 • (timedHop p).2) := by
  let f := fun t => latticeCoulomb A V (p.2.1.val t) (sqrt (timedHop p).1 • (timedHop p).2)
  rw [latticeCostAfter,intervalIntegral.integral_of_le (hs.1.trans hs.2),
    intervalIntegral.integral_of_le hs.2]
  change (∫ t in Ioc 0 T,(Ioi p.1).indicator f t) = _
  rw [setIntegral_indicator measurableSet_Ioi]
  have e : Ioc 0 T∩Ioi p.1=Ioc p.1 T := Set.ext fun t =>
    ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [e]

private theorem after_cost_measurable {T : ℝ} (hT : 0≤T) (A : ReciprocalCoordinates) (V : ℝ) :
    Measurable (@latticeCostAfter T A V) := by
  let P := ℝ×NeutralHopSample T
  have ev : Continuous (fun q : RadialHistory T×ℝ => q.1.val q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have r : Measurable (fun q : P×ℝ => q.1.2.1.val q.2) :=
    ev.measurable.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
  have z : Measurable (fun p : P => sqrt (timedHop p).1 • (timedHop p).2) :=
    ((continuous_sqrt.measurable.comp (measurable_fst.comp measurable_timedHop)).smul (measurable_snd.comp measurable_timedHop))
  have m := (measurable_lattice_gauss_cost A V).comp (r.prodMk (z.comp measurable_fst))
  have m' : Measurable (fun q : P×ℝ => if q.1.1<q.2 then
      latticeCoulomb A V (q.1.2.1.val q.2) (sqrt (timedHop q.1).1 • (timedHop q.1).2) else 0) :=
    m.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd) measurable_const
  change Measurable (fun p : P => ∫ t in (0:ℝ)..T, if p.1<t then
    latticeCoulomb A V (p.2.1.val t) (sqrt (timedHop p).1 • (timedHop p).2) else 0)
  simp_rw [intervalIntegral.integral_of_le hT]
  exact (m'.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))).measurable

private theorem after_cost_bounds {T : ℝ} (hT : 0≤T) (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V) :
    ∃ C : ℝ, ∀ p : ℝ × NeutralHopSample T, 0≤latticeCostAfter A V p ∧ latticeCostAfter A V p≤coulombClock C p.2.1 := by
  obtain ⟨C,cp,cap⟩ := lattice_coulomb_bound A hV
  refine ⟨C,fun p => ?_⟩
  let R := p.2.1
  let z := sqrt (timedHop p).1 • (timedHop p).2
  let G := fun t => if p.1<t then latticeCoulomb A V (R.val t) z else 0
  let M := fun t => C*(1+(R.val t)⁻¹)
  have m : Measurable G := ((measurable_lattice_gauss_cost A V).comp
    (R.val.continuous.measurable.prodMk (measurable_const (a:=z)))).ite
    (measurableSet_lt measurable_const measurable_id) measurable_const
  have bd (t : ℝ) (ht : t∈Icc 0 T) : 0≤G t ∧ G t≤M t := by
    have r := R.property t ht
    dsimp [G,M]
    split
    · have h := cap r z
      exact ⟨h.2.1,h.2.2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) cp.le)⟩
    · exact ⟨le_rfl,by positivity⟩
  have mi : IntervalIntegrable M volume 0 T :=
    (continuousOn_const.mul (continuousOn_const.add (R.val.continuous.continuousOn.inv₀
      (fun t ht => (R.property t ht).ne')))).intervalIntegrable_of_Icc hT
  have gi : IntervalIntegrable G volume 0 T := by
    apply mi.mono_fun' m.aestronglyMeasurable
    rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := bd t ⟨ht.1.le,ht.2⟩
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  exact ⟨intervalIntegral.integral_nonneg hT (fun t ht => (bd t ht).1),
    intervalIntegral.integral_mono_on hT gi mi (fun t ht => (bd t ht).2)⟩

/-- The noncubic threshold for the lifted path expression. The two
marginals refer to the same history, so the Coulomb and Wilson marks
can be correlated. This implication only uses moments of the path. -/
theorem lattice_marked_charge_threshold {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V)
    (K : Kernel ℝ (NeutralHopSample T)) [IsMarkovKernel K]
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν]
    (hop : ∀ s∈Ioc 0 T, (K s).map (fun x => timedHop (s,x)) =
      (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ))
    (rad : ∀ s∈Ioc 0 T, (K s).map Prod.fst = neutralRadialLaw ν) :
    let μ := slabTimeLaw m T ⊗ₘ K
    let X := fun p : ℝ×NeutralHopSample T => (Function.uncurry (latticeHeatChord A V)) (timedHop p)+latticeCostAfter A V p
    let L := fun u : ℝ => ∫ p, exp (-(u*X p)) ∂μ
    (∀ e : ℝ, Integrable (fun p => exp (-(e^2*X p))) μ) ∧
    (∀ n : ℕ,n≤9 → iteratedDerivWithin n L (Ici 0) 0=(-1:ℝ)^n*∫ p,X p^n ∂μ) ∧
    Tendsto (fun e : ℝ => (L (e^2)-chargeMomentPolynomial μ X (e^2))/e^20) (𝓝[>] 0) atTop := by
  intro μ X L
  letI := slab_time_probability hm hT
  let W := Function.uncurry (latticeHeatChord A V)
  let Z := W ∘ @timedHop T
  let G := @latticeCostAfter T A V
  let R := fun p : ℝ×NeutralHopSample T => p.2.1
  have mr : Measurable R := measurable_fst.comp measurable_snd
  have mw := lattice_heat_chord_measurable A V
  have mz : Measurable Z := mw.comp measurable_timedHop
  have mg := after_cost_measurable hT.le A V
  have mx : Measurable X := mz.add mg
  have z0 (p) : 0≤Z p := lattice_heat_chord_nonneg A hV _ _
  obtain ⟨C,cap⟩ := after_cost_bounds hT.le A hV
  have x0 (p) : 0≤X p := add_nonneg (z0 p) (cap p).1
  have time := ae_slab_time hm hT
  have rlaw := marked_common_marginal (slabTimeLaw m T) K R mr _ (time.mono rad)
  have hlaw := marked_common_marginal (slabTimeLaw m T) K timedHop measurable_timedHop _ (time.mono hop)
  have power_map (n : ℕ) : Integrable (fun p => W p^n)
      ((quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ)) ↔ Integrable (fun p => Z p^n) μ := by
    rw [←hlaw]
    exact integrable_map_measure (mw.pow_const n).aestronglyMeasurable measurable_timedHop.aemeasurable
  obtain ⟨win,wout⟩ := lattice_neutral_wilson_moments A hV hk
  have zfin (n : ℕ) (hn : n≤9) := (power_map n).1 (win n hn)
  have gfin (n : ℕ) := (uniform_gauss_moments hT.le ν C n μ R mr rlaw G mg
    (.of_forall fun p => (cap p).1) (.of_forall fun p => (cap p).2)).1
  have fin (n : ℕ) (hn : n≤9) : Integrable (fun p => X p^n) μ := by
    apply (((zfin n hn).add (gfin n)).const_mul ((2:ℝ)^n)).mono' (mx.pow_const _).aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    have xz : X p=Z p+G p := rfl
    rw [Real.norm_of_nonneg (pow_nonneg (x0 p) _),xz]
    rcases le_total (Z p) (G p) with h|h
    · calc
        _ ≤ (2*G p)^n := pow_le_pow_left₀ (x0 p) (by linarith only [h,xz]) _
        _ ≤ _ := by rw [mul_pow]; change _≤(2:ℝ)^n*(Z p^n+G p^n); gcongr; linarith [pow_nonneg (z0 p) n]
    · calc
        _ ≤ (2*Z p)^n := pow_le_pow_left₀ (x0 p) (by linarith only [h,xz]) _
        _ ≤ _ := by rw [mul_pow]; change _≤(2:ℝ)^n*(Z p^n+G p^n); gcongr; linarith [pow_nonneg (cap p).1 n]
  have inf : ¬ Integrable (fun p => X p^10) μ := by
    intro h
    apply wout
    apply (power_map 10).2
    apply h.mono' (mz.pow_const _).aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (z0 p) _)]
    exact pow_le_pow_left₀ (z0 p) (le_add_of_nonneg_right (cap p).1) _
  refine ⟨fun e => ?_,laplace_charge_jet_of_moments μ mx x0 fin,divergent_twentieth_of_moments μ mx x0 fin inf⟩
  apply Integrable.of_bound (C:=1) (by fun_prop)
  exact ae_of_all _ fun p => (Real.norm_of_nonneg (exp_pos _).le).trans_le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg e) (x0 p))))

end UV.SeamResummed

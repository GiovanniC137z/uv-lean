import UV.NeutralTipWilsonVacuum
import UV.NeutralTipDuhamelColumn
import UV.NeutralTipGroundCharge
import UV.NeutralTipTimeAverage

/-! The capped onsite Coulomb potential in the one-pair channel. The
separation is sampled at creation and kept fixed through the rest of the
slab, while the radius continues to evolve. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory ProbabilityTheory Real Filter Set UV.OpticalPairVolume UV.NeutralTipMaxwell UV.NeutralTipCharge
open scoped Topology ComplexInnerProductSpace
open private positive_min from UV.OpticalVolumeRadial

private def stepAt {T : ℝ} (s : ℝ) (x : NeutralHopSample T) := sqrt (x.1.val s) • x.2

/-- Truncate the potential before time integration, as for a bounded
multiplication perturbation of the radial operator. -/
def cappedHopCost {T : ℝ} (d s : ℝ) (n : ℕ) (x : NeutralHopSample T) : ℝ :=
  cubicChord d (timedHop (s,x)) + ∫ t in s..T,
    min (coulombEnergy (fun _ => d) ((2*π/d)^3) (x.1.val t) (stepAt s x)) (n:ℝ)

private theorem step_measurable {T : ℝ} (s : ℝ) : Measurable (@stepAt T s) := by
  have ev : Continuous (fun x : NeutralHopSample T => x.1.val s) := (continuous_eval_const (F:=C(ℝ,ℝ)) s).comp (continuous_subtype_val.comp (continuous_fst (Y:=HeatStepSpace)))
  exact ev.measurable.sqrt.smul measurable_snd

private theorem capped_measurable {T s d : ℝ} (hd : 0<d) (hs : s≤T) (n : ℕ) :
    Measurable (@cappedHopCost T d s n) := by
  have ce : Continuous (fun q : NeutralHopSample T × ℝ => q.1.1.val q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have me := (measurable_coulomb_energy (fun _ => d) ((2*π/d)^3)).comp
    (ce.measurable.prodMk ((step_measurable s).comp measurable_fst))
  have mi := ((me.min (measurable_const (a:=(n:ℝ)))).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioc s T))).measurable
  change Measurable (fun x : NeutralHopSample T => cubicChord d (timedHop (s,x)) + _)
  simp only [intervalIntegral.integral_of_le hs]
  exact ((heat_chord_measurable hd (by positivity)).comp
    (measurable_timedHop.comp measurable_prodMk_left)).add mi

private theorem capped_nonneg {T d s : ℝ} (hd : 0<d) (hs : s∈Icc 0 T) (n : ℕ)
    (x : NeutralHopSample T) : 0≤cappedHopCost d s n x := by
  obtain ⟨_,_,hn,_,_,_⟩ := heat_chord_bounds hd
  apply add_nonneg (hn _ _) (intervalIntegral.integral_nonneg hs.2 ?_)
  intro t ht
  have hr := x.1.property t ⟨hs.1.trans ht.1,ht.2⟩
  exact le_min (coulomb_energy_bound hd (fun _ => le_rfl) (by positivity) hr _).2.1 (Nat.cast_nonneg _)

private theorem cap_exact_on_path {T d s : ℝ} (hd : 0<d) (hs : s∈Icc 0 T)
    (x : NeutralHopSample T) :
    ∀ᶠ n : ℕ in atTop, cappedHopCost d s n x = timedPhysicalCost d (s,x) := by
  let V := (2*π/d)^3
  have hv : 0<V := by dsimp [V]; positivity
  obtain ⟨ε,hε,_,low⟩ := positive_min (hs.1.trans hs.2) x.1
  obtain ⟨N,hN⟩ := exists_nat_ge ((26/(V*d^3))*ε⁻¹)
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold cappedHopCost timedPhysicalCost
  dsimp only at *
  rw [coulomb_after_eq_interval hs]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.2]
  intro t ht
  have mem : t∈Icc 0 T := ⟨hs.1.trans ht.1,ht.2⟩
  apply min_eq_left
  exact (coulomb_energy_bound hd (fun _ => le_rfl) hv (x.1.property t mem) _).2.2.trans
    ((mul_le_mul_of_nonneg_left (inv_anti₀ hε (low t mem)) (by positivity)).trans
    (hN.trans (by exact_mod_cast hn)))

/-- For every finite preparation and every real electric charge, removing
the cutoff commutes with the photon-averaged radial matrix element on
the path side. The cutoff needed for equality may depend on the path. -/
theorem neutral_capped_readout_limit {T d s : ℝ} (hd : 0<d) (hs : s∈Icc 0 T)
    (μ : Measure (NeutralHopSample T)) [IsFiniteMeasure μ] (e : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, exp (-(e^2*cappedHopCost d s n x)) ∂μ) atTop
      (𝓝 (∫ x, exp (-(e^2*timedPhysicalCost d (s,x))) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (measurable_const.mul (capped_measurable hd hs.2 n)).neg.exp.aestronglyMeasurable) (integrable_const 1)
  · intro n
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (capped_nonneg hd hs n x)))
  · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((cap_exact_on_path hd hs x).mono
      fun n h => congrArg (fun q => exp (-(e^2*q))) h.symm)

/-- Free photon vacuum average in the capped radial path integral. One
field serves every positive-depth history, heat step, time and origin. -/
theorem neutral_capped_wilson_average {T d : ℝ} (hd : 0<d) :
    ∃ (P : Measure (MaxwellModes→ℝ)) (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ),
      IsProbabilityMeasure P ∧ Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2) ∧
      ∀ (s : ℝ) (hs : s∈Icc 0 T) (x : NeutralHopSample T), x.1.val s≤1 →
      ∀ (origin : UV.SectorPlane.Spatial) (n : ℕ) (e : ℝ),
      let t : ChordSlot := (⟨x.1.val s,x.1.property s hs⟩,origin,stepAt s x)
      let G := ∫ u in s..T, min (coulombEnergy (fun _ => d) ((2*π/d)^3) (x.1.val u) (stepAt s x)) (n:ℝ)
      (∫ A, ((exp (-(e^2*G)):ℝ):ℂ)*Complex.exp (((e*Z t A:ℝ):ℂ)*Complex.I) ∂P) =
        (exp (-(e^2*cappedHopCost d s n x)):ℂ) := by
  obtain ⟨P,Z,prob,_,joint,_,char⟩ := spatial_wilson_vacuum hd (fun _ => le_rfl)
    (show 0<(2*π/d)^3 by positivity)
  refine ⟨P,Z,prob,joint,?_⟩
  intro s hs x hi origin n e t G
  have radius : x.1.val s ∈ Ioc (0:ℝ) 1 := ⟨x.1.property s hs,hi⟩
  have term : cubicChord d (timedHop (s,x)) = variance (fun _ => d) ((2*π/d)^3) t.1 t.2.2/2 := by
    exact if_pos radius
  rw [integral_const_mul,char,←Complex.ofReal_mul,←exp_add]
  congr 2
  change -(e^2*G) + _ = -(e^2*(cubicChord d (timedHop (s,x))+G))
  rw [term]
  ring

private abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- Combine a bounded-potential readout of the *unperturbed* one-pair
sector with the form variation. The transfer hypothesis is at g=0 and
uses only the post-creation time interval. The cutoff and the vacuum
factor disappear from the derivative by proof. -/
theorem normalized_neutral_hop_of_capped_transfer {T d a m e : ℝ} (ht : 0<T) (hd : 0<d)
    (ha : 0<a) (μ : Measure (NeutralHopSample T)) [IsProbabilityMeasure μ]
    {U B : Op H} (hU : IsSelfAdjoint U) (hB : IsSelfAdjoint B) (v pair w : H)
    (unit : ‖v‖=1) (orth : ⟪pair,v⟫=0) (eigen : (U*U) v=a • v) (hop : B (U v)=a • U w)
    (readout : ∀ s∈Ioo 0 T, Tendsto (fun n : ℕ =>
      ((exp (-(T-s)/a)*slabWeight m T s*(∫ x, exp (-(e^2*cappedHopCost d s n x)) ∂μ):ℝ):ℂ))
      atTop (𝓝 ⟪pair,cfc (inverseHeat (T-s)) (U*U) w⟫)) :
    let V := fun g => cfc (inverseHeat T) (formResolvent U B g) v
    HasDerivAt (fun g => ⟪pair,V g⟫ / ⟪v,V g⟫)
      (-(positiveSlabHop d m (Kernel.const ℝ μ) (e^2):ℂ)) 0 := by
  intro V
  have sa : IsSelfAdjoint (U*U) := by change star (U*U)=_; simp only [star_mul,hU.star_eq]
  have slice (s : ℝ) (hs : s∈Ioo 0 T) :
      ⟪pair,cfc (inverseHeat (T-s)) (U*U) w⟫ =
      ((exp (-(T-s)/a)*slabWeight m T s*∫ x,exp (-(e^2*timedPhysicalCost d (s,x))) ∂μ:ℝ):ℂ) := by
    have lim := (neutral_capped_readout_limit hd ⟨hs.1.le,hs.2.le⟩ μ e).const_mul (exp (-(T-s)/a)*slabWeight m T s)
    exact tendsto_nhds_unique (readout s hs) (Complex.continuous_ofReal.continuousAt.tendsto.comp lim)
  have transfer : ⟪pair,oneHopTransfer (U*U) T a w⟫ =
      ((exp (-T/a)*positiveSlabHop d m (Kernel.const ℝ μ) (e^2):ℝ):ℂ) := by
    rw [one_hop_transfer_pairing ha _ sa,positiveSlabHop,intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo,←integral_const_mul,←integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [slice s hs,←Complex.ofReal_mul,Kernel.const_apply,←mul_assoc,←mul_assoc,←exp_add]
    rw [show -s/a + -(T-s)/a = -T/a by ring, mul_assoc]
  have deriv := normalized_slab_duhamel_column hU hB ht ha v pair w unit orth eigen hop
  dsimp only at deriv
  rw [transfer,Complex.ofReal_mul,neg_div] at deriv
  simpa only [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')] using deriv

/-- For the neutral radial mode, a stationary tilted radial law and an
independent unit-depth heat step determine both marked marginals. Once
the unperturbed pair-sector readout holds, the actual normalized complex
matrix element of the form pencil has the stated real signed response. -/
theorem neutral_form_hopping_threshold {T d a m κ : ℝ} (ht : 0<T) (hd : 0<d)
    (ha : 0<a) (hm : 0<m) (hk : 0<κ)
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] [NeZero ν]
    (stationary : ∀ s∈Ioc 0 T, (neutralRadialLaw ν).map (fun r => r.val s) =
      quarticRadiusLaw neutralChargeDensity)
    (U B : ℝ → Op H) (saU : ∀ e, IsSelfAdjoint (U e)) (saB : ∀ e, IsSelfAdjoint (B e))
    (v pair : H) (w : ℝ→H) (unit : ‖v‖=1) (orth : ⟪pair,v⟫=0)
    (eigen : ∀ e, (U e*U e) v=a • v) (hop : ∀ e, B e (U e v)=a • U e (w e)) :
    let μ := (neutralRadialLaw ν).prod (heatStepLaw κ)
    let K := Kernel.const ℝ μ
    let P := fun e : ℝ => slabMass m T * chargeMomentPolynomial (slabTimeLaw m T ⊗ₘ K)
      (@timedPhysicalCost T d) (e^2)
    let V := fun e g => cfc (inverseHeat T) (formResolvent (U e) (B e) g) v
    let F := fun e => -(deriv (fun g => ⟪pair,V e g⟫ / ⟪v,V e g⟫) 0).re
    (∀ e s, s∈Ioo 0 T → Tendsto (fun n : ℕ =>
      ((exp (-(T-s)/a)*slabWeight m T s*(∫ x, exp (-(e^2*cappedHopCost d s n x)) ∂μ):ℝ):ℂ))
      atTop (𝓝 ⟪pair,cfc (inverseHeat (T-s)) (U e*U e) (w e)⟫)) →
    (∀ e, F e = positiveSlabHop d m K (e^2)) ∧
    (∀ k : ℕ, k≤9 → iteratedDerivWithin k (positiveSlabHop d m K) (Ici 0) 0 =
      slabMass m T * ((-1:ℝ)^k * ∫ x, timedPhysicalCost d x^k ∂(slabTimeLaw m T ⊗ₘ K))) ∧
    Tendsto (fun e => (F e-P e)/e^20) (𝓝[>] 0) atTop := by
  intro μ K P V F readout
  letI := neutral_law_probability ht.le ν
  letI := heat_step_probability hk
  letI : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  letI : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (Kernel.const ℝ μ))
  obtain ⟨hρ,mρ,nn,⟨M,hM,bd⟩,tip⟩ := neutral_density_data
  letI := hρ
  have marked (s : ℝ) (hs : s∈Ioc 0 T) :
      (K s).map (fun x => timedHop (s,x))=(quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ) := by
    have me : Measurable (fun r : RadialHistory T => r.val s) :=
      ((continuous_eval_const (F:=C(ℝ,ℝ)) s).comp continuous_subtype_val).measurable
    change Measure.map (Prod.map (fun r : RadialHistory T => r.val s) id) ((neutralRadialLaw ν).prod (heatStepLaw κ)) = _
    rw [←Measure.map_prod_map _ _ me measurable_id,Measure.map_id,stationary s hs]
  have rad (s : ℝ) (_ : s∈Ioc 0 T) : (K s).map Prod.fst=neutralRadialLaw ν := by
    change Measure.map Prod.fst ((neutralRadialLaw ν).prod (heatStepLaw κ))=_
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have time := time_averaged_one_hop_obstruction ht hd hk hm K mρ (fun r _ => nn r) hM
    (sq_pos_of_pos actual_neutral_tip.1) bd tip ν marked rad
  have response (e : ℝ) : F e=positiveSlabHop d m K (e^2) := by
    have h := (normalized_neutral_hop_of_capped_transfer ht hd ha μ (saU e) (saB e)
      v pair (w e) unit orth (eigen e) (hop e) (readout e)).deriv
    dsimp only [F,V]
    rw [h,Complex.neg_re,Complex.ofReal_re,neg_neg]
  exact ⟨response,time.2.1,time.2.2.2.congr (fun e => by rw [response])⟩

end UV.SeamResummed

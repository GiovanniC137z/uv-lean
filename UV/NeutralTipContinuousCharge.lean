import UV.NeutralTipContinuousPath
import UV.NeutralTipTenthDifference
import UV.NeutralTipLatticeSlab
import Mathlib.Analysis.Convex.Integral

/-! Electric moments of the one-hop path expression for the constructed
continuous quartic law. The heat mark is sampled at the same radius
that enters the subsequent full reciprocal-lattice Coulomb evolution. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory ProbabilityTheory Set Filter Real UV.OpticalPairVolume UV.SectorPlane
open UV.NeutralTipCharge UV.NeutralTipMaxwell UV.NeutralTipPair
open scoped ENNReal Topology
open private UV.OpticalPairVolume.preparedWeight UV.OpticalPairVolume.prepared_weight_measure
  UV.OpticalPairVolume.prepared_weight_measurable from UV.NeutralTipGroundKernel
open private after_cost_measurable after_cost_bounds from UV.NeutralTipLatticePath
open UV.ContinueCollarHSIdentity

private abbrev prepared := quarticRadiusLaw neutralChargeDensity
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private theorem prepared_clock_density (C : ℝ) :
    Integrable (fun r : ℝ => (C*(1+r⁻¹))^4) prepared := by
  obtain ⟨B,hB,bd⟩ := neutral_density_data.2.2.2.1
  unfold prepared
  rw [UV.OpticalPairVolume.prepared_weight_measure,integrable_withDensity_iff_integrable_smul'
    UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply Integrable.of_bound (C:=B*C^4*16) ((UV.OpticalPairVolume.prepared_weight_measurable.ennreal_toReal.mul
    (by fun_prop : Measurable (fun r : ℝ => (C*(1+r⁻¹))^4))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  have f : neutralChargeDensity r=UV.OpticalCurrentCone.neutralProfile r^2 := by
    simp only [neutralChargeDensity,physicalTipDensity,indicator_of_mem hr,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  have h : ‖(UV.OpticalPairVolume.preparedWeight r).toReal • (C*(1+r⁻¹))^4‖ =
      neutralChargeDensity r*C^4*(r+1)^4 := by
    rw [smul_eq_mul,UV.OpticalPairVolume.preparedWeight,ENNReal.toReal_ofReal (by positivity),f,
      Real.norm_of_nonneg (by positivity)]
    field_simp [hr.1.ne']
  simp only [smul_eq_mul] at h
  rw [h]
  have pr := pow_le_pow_left₀ (show 0≤r+1 by linarith [hr.1]) (show r+1≤2 by linarith [hr.2]) 4
  norm_num at pr
  exact mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (bd r hr.1)) (by positivity)) pr
    (by positivity) (by positivity)

/-- The fourth moment of the integrated Coulomb majorant follows from
the exact one-time marginal, without any independently specified tilted law. -/
theorem neutral_continuous_clock_fourth {T : ℝ} (hT : 0<T) (C : ℝ) :
    Integrable (fun r => coulombClock C r^4) (neutralContinuousRadialLaw hT) := by
  let μ := neutralContinuousRadialLaw hT
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability hT
  let τ : Measure ℝ := volume.restrict (Ioc (0:ℝ) T)
  let f := fun r : ℝ => C*(1+r⁻¹)
  have mf : Measurable f := by dsimp [f]; fun_prop
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let F := fun a : ℝ×RadialHistory T => (f (a.2.val a.1))^4
  have ev : Continuous (fun a : ℝ×RadialHistory T => a.2.val a.1) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have mF : Measurable F := (mf.comp ev.measurable).pow_const 4
  have me (s : ℝ) : Measurable (fun r : RadialHistory T => r.val s) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have law (s : ℝ) : μ.map (fun r => r.val s)=prepared := neutral_continuous_radial_marginal hT s
  have joint : Integrable F (τ.prod μ) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro s
      apply (integrable_map_measure (mf.pow_const 4).aestronglyMeasurable (me s).aemeasurable).mp
      rw [law]
      exact prepared_clock_density C
    · have e (s : ℝ) : (∫ r, ‖F (s,r)‖ ∂μ)=∫ r, ‖f r^4‖ ∂prepared := by
        rw [←law s,integral_map (me s).aemeasurable (mf.pow_const 4).norm.aestronglyMeasurable]
      simpa only [e] using (integrable_const (μ:=τ) (∫ r, ‖f r^4‖ ∂prepared))
  apply (joint.integral_prod_right.const_mul (T^3)).mono' ((measurable_coulomb_clock hT.le C).pow_const 4).aestronglyMeasurable
  apply ae_of_all
  intro r
  change ‖coulombClock C r ^ 4‖ ≤ T^3*(∫ s,f (r.val s)^4 ∂τ)
  rw [Real.norm_of_nonneg (by positivity),coulombClock,intervalIntegral.integral_of_le hT.le]
  have cf : ContinuousOn (fun s => f (r.val s)) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.add (r.val.continuous.continuousOn.inv₀ (fun t ht => (r.property t ht).ne')))
  have cap := (show Even 4 by decide).convexOn_pow (𝕜:=ℝ) |>.map_set_average_le
    (continuous_id.pow 4).continuousOn isClosed_univ
    (s:=Set.univ) (μ:=volume) (t:=Ioc 0 T) (f:=fun s => f (r.val s))
    (by simp [Real.volume_Ioc,hT]) (by simp [Real.volume_Ioc])
    (.of_forall fun _ => mem_univ _) (cf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((cf.pow 4).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [setAverage_eq,volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul,mul_pow] at cap
  change (∫ s,f (r.val s) ∂τ)^4 ≤ _
  change (T⁻¹)^4 * (∫ s,f (r.val s) ∂τ)^4 ≤ T⁻¹ * ∫ s,f (r.val s)^4 ∂τ at cap
  field_simp [hT.ne'] at cap
  convert cap using 1

/-- Joint preparation of the physical hopping time, the continuous radial
history and the independent lifted three-dimensional heat sample. -/
def neutralContinuousHopLaw (m κ : ℝ) {T : ℝ} (hT : 0<T) : Measure (ℝ×NeutralHopSample T) :=
  slabTimeLaw m T ⊗ₘ Kernel.const ℝ ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))

theorem neutral_continuous_hop_probability {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m) :
    IsProbabilityMeasure (neutralContinuousHopLaw m κ hT) := by
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := slab_time_probability hm hT
  unfold neutralContinuousHopLaw
  infer_instance

private theorem hop_maps {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m) :
    (neutralContinuousHopLaw m κ hT).map timedHop=prepared.prod (heatStepLaw κ) ∧
    (neutralContinuousHopLaw m κ hT).map (fun p => p.2.1)=neutralContinuousRadialLaw hT := by
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := slab_time_probability hm hT
  constructor
  · apply marked_common_marginal _ _ _ measurable_timedHop
    apply ae_of_all
    intro s
    have me : Measurable (fun r : RadialHistory T => r.val s) :=
      ((continuous_eval_const _).comp continuous_subtype_val).measurable
    change Measure.map (Prod.map (fun r : RadialHistory T => r.val s) id)
      ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))=_
    rw [←Measure.map_prod_map _ _ me measurable_id,Measure.map_id,neutral_continuous_radial_marginal hT]
  · apply marked_common_marginal _ _ _ (measurable_fst.comp measurable_snd)
    apply ae_of_all
    intro s
    change Measure.map Prod.fst ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))=_
    rw [Measure.map_fst_prod,measure_univ,one_smul]

private theorem lower_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : Ω→ℝ} (mG : Measurable G) (nn : ∀ p,0≤G p) {k n : ℕ} (hk : k≤n)
    (hi : Integrable (fun p => G p^n) μ) : Integrable (fun p => G p^k) μ := by
  apply ((integrable_const (1:ℝ)).add hi).mono' (mG.pow_const _).aestronglyMeasurable
  apply ae_of_all
  intro p
  rw [Real.norm_of_nonneg (pow_nonneg (nn p) _)]
  change G p^k≤1+G p^n
  by_cases hp : G p≤1
  · linarith only [pow_le_one₀ (nn p) hp (n:=k),pow_nonneg (nn p) n]
  · linarith only [pow_le_pow_right₀ (le_of_not_ge hp) hk]

/-- For the actual path expression the electric response exists at every
real charge. Its tenth absolute moment diverges, its first four moments
are finite, and finiteness through order nine is equivalent to the ninth
moment of the evolving Coulomb energy alone. -/
theorem neutral_continuous_charge_moments {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    (b : CellBasis) :
    let μ := neutralContinuousHopLaw m κ hT
    let X := @cellTimedCost T b
    let G := @latticeCostAfter T (reciprocalCell b) (boxVolume b)
    (∀ e : ℝ, Integrable (fun p => exp (-(e^2*X p))) μ ∧
      (∫ p,exp (-(e^2*X p)) ∂μ)∈Ioc (0:ℝ) 1) ∧
    (∀ n : ℕ,n≤4 → Integrable (fun p => X p^n) μ) ∧
    (¬ Integrable (fun p => X p^10) μ) ∧
    ((∀ n : ℕ,n≤9 → Integrable (fun p => X p^n) μ) ↔ Integrable (fun p => G p^9) μ) := by
  intro μ X G
  letI : IsProbabilityMeasure μ := neutral_continuous_hop_probability hT hk hm
  let W := Function.uncurry (latticeHeatChord (reciprocalCell b) (boxVolume b))
  let Z := W ∘ @timedHop T
  have hV := box_volume_pos b
  have maps := hop_maps hT hk hm
  have mw : Measurable W := lattice_heat_chord_measurable _ _
  have mz : Measurable Z := mw.comp measurable_timedHop
  have mg : Measurable G := after_cost_measurable hT.le _ _
  have mx : Measurable X := mz.add mg
  obtain ⟨C,cap⟩ := after_cost_bounds (T:=T) hT.le (reciprocalCell b) hV
  have g0 (p) : 0≤G p := (cap p).1
  have z0 (p) : 0≤Z p := lattice_heat_chord_nonneg _ hV _ _
  have x0 (p) : 0≤X p := add_nonneg (z0 p) (g0 p)
  obtain ⟨win,wout⟩ := lattice_neutral_wilson_moments (reciprocalCell b) hV hk
  have mark (n : ℕ) : Integrable (fun p => W p^n) (prepared.prod (heatStepLaw κ)) ↔ Integrable (fun p => Z p^n) μ := by
    rw [←maps.1]
    exact integrable_map_measure (mw.pow_const n).aestronglyMeasurable measurable_timedHop.aemeasurable
  have sum (n : ℕ) (hn : n≤9) (hi : Integrable (fun p => G p^n) μ) : Integrable (fun p => X p^n) μ := by
    apply ((((mark n).mp (win n hn)).add hi).const_mul ((2:ℝ)^(n-1))).mono' (mx.pow_const _).aestronglyMeasurable
    exact .of_forall fun p => (Real.norm_of_nonneg (pow_nonneg (x0 p) _)).trans_le (add_pow_le (z0 p) (g0 p) n)
  have fourth : Integrable (fun p => G p^4) μ := by
    have fp := neutral_continuous_clock_fourth hT C
    rw [←maps.2] at fp
    apply ((integrable_map_measure ((measurable_coulomb_clock hT.le C).pow_const 4).aestronglyMeasurable
      (measurable_fst.comp measurable_snd).aemeasurable).mp fp).mono' (mg.pow_const _).aestronglyMeasurable
    exact .of_forall fun p => (Real.norm_of_nonneg (pow_nonneg (g0 p) _)).trans_le (pow_le_pow_left₀ (g0 p) (cap p).2 _)
  refine ⟨fun e => ?_,fun n hn => sum n (by omega) (lower_power mg g0 hn fourth),?_,⟨?_,?_⟩⟩
  · have le (p) : exp (-(e^2*X p))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (x0 p)))
    have hi : Integrable (fun p => exp (-(e^2*X p))) μ := Integrable.of_bound
      (by fun_prop) 1 (.of_forall fun p => (Real.norm_of_nonneg (exp_nonneg _)).trans_le (le p))
    exact ⟨hi,integral_exp_pos hi,(integral_mono hi (integrable_const (1:ℝ)) le).trans_eq (by simp)⟩
  · intro hi
    apply wout ((mark 10).mpr (hi.mono' (mz.pow_const _).aestronglyMeasurable _))
    exact .of_forall fun p => (Real.norm_of_nonneg (pow_nonneg (z0 p) _)).trans_le
      (pow_le_pow_left₀ (z0 p) (le_add_of_nonneg_right (g0 p)) _)
  · intro fin
    apply (fin 9 le_rfl).mono' (mg.pow_const _).aestronglyMeasurable
    exact .of_forall fun p => (Real.norm_of_nonneg (pow_nonneg (g0 p) _)).trans_le
      (pow_le_pow_left₀ (g0 p) (le_add_of_nonneg_left (z0 p)) _)
  · exact fun hi n hn => sum n hn (lower_power mg g0 hn hi)

private theorem physical_cost_data {T : ℝ} (hT : 0<T) (b : CellBasis) :
    Measurable (@cellTimedCost T b) ∧ ∀ p,0≤@cellTimedCost T b p := by
  obtain ⟨_,cap⟩ := after_cost_bounds (T:=T) hT.le (reciprocalCell b) (box_volume_pos b)
  exact ⟨((lattice_heat_chord_measurable _ _).comp measurable_timedHop).add
    (after_cost_measurable hT.le _ _),fun p =>
      add_nonneg (lattice_heat_chord_nonneg _ (box_volume_pos b) _ _) (cap p).1⟩

/-- The first four squared-charge derivatives at zero exist for the
constructed slab probability. A ninth Coulomb moment gives all nine
derivatives and the divergent twentieth-order electric remainder. -/
theorem neutral_continuous_charge_jet {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    (b : CellBasis) :
    let μ := neutralContinuousHopLaw m κ hT
    let X := @cellTimedCost T b
    let G := @latticeCostAfter T (reciprocalCell b) (boxVolume b)
    let L := fun u : ℝ => ∫ p, exp (-(u*X p)) ∂μ
    (∀ n : ℕ,n≤4 → iteratedDerivWithin n L (Ici 0) 0=(-1:ℝ)^n*∫ p,X p^n ∂μ) ∧
    (Integrable (fun p => G p^9) μ →
      (∀ n : ℕ,n≤9 → iteratedDerivWithin n L (Ici 0) 0=(-1:ℝ)^n*∫ p,X p^n ∂μ) ∧
      Tendsto (fun e : ℝ => (L (e^2)-chargeMomentPolynomial μ X (e^2))/e^20) (𝓝[>] 0) atTop) := by
  intro μ X G L
  letI : IsProbabilityMeasure μ := neutral_continuous_hop_probability hT hk hm
  have moments := neutral_continuous_charge_moments hT hk hm b
  obtain ⟨mx,x0⟩ := physical_cost_data hT b
  refine ⟨laplace_charge_jet_of_finite_moments μ mx x0 moments.2.1,fun cost => ?_⟩
  have fin := moments.2.2.2.mpr cost
  exact ⟨laplace_charge_jet_of_moments μ mx x0 fin,
    divergent_twentieth_of_moments μ mx x0 fin moments.2.2.1⟩

/-- Eleven physical squared-charge samples detect the obstruction directly.
No choice of finite Taylor coefficients through the tenth power of squared
charge fits this path response with a little-o remainder at zero. -/
theorem neutral_continuous_charge_tenth_obstruction {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    (b : CellBasis) :
    let μ := neutralContinuousHopLaw m κ hT
    let X := @cellTimedCost T b
    let L := fun u : ℝ => ∫ p,exp (-(u*X p)) ∂μ
    Tendsto (fun h : ℝ => (fwdDiff h)^[10] L 0/h^10) (𝓝[>] 0) atTop ∧
    (∀ c : ℕ→ℝ, let P := fun u : ℝ => ∑ j ∈ Finset.range 11,c j*u^j
      L 0=P 0 → ¬Tendsto (fun u : ℝ => (L u-P u)/u^10) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ c : ℕ→ℝ, let P := fun e : ℝ => ∑ j ∈ Finset.range 21,c j*e^j
      L 0=P 0 → ¬Tendsto (fun e : ℝ => (L (e^2)-P e)/e^20) (𝓝[≠] 0) (𝓝 0)) := by
  intro μ X L
  letI : IsProbabilityMeasure μ := neutral_continuous_hop_probability hT hk hm
  have inf := (neutral_continuous_charge_moments hT hk hm b).2.2.1
  obtain ⟨mx,x0⟩ := physical_cost_data hT b
  exact ⟨tenth_difference_of_infinite_moment μ mx x0 inf,
    no_tenth_expansion_of_infinite_moment μ mx x0 inf,no_twentieth_electric_expansion μ mx x0 inf⟩

open scoped ComplexInnerProductSpace

/-- The exact remaining operator implication for the constructed path law.
The transfer and vacuum-action hypotheses identify both hopping derivatives
at every real charge, independently of the ninth Coulomb moment. -/
theorem neutral_continuous_hopping_derivative_of_transfer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {T κ m a : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m) (ha : 0<a) (b : CellBasis)
    (U B : ℝ → H →L[ℂ] H) (sU : ∀ e,IsSelfAdjoint (U e)) (sB : ∀ e,IsSelfAdjoint (B e))
    (v pair : H) (w : ℝ→H) (unit : ‖v‖=1) (orth : ⟪pair,v⟫=0)
    (eigen : ∀ e,(U e*U e) v=a • v) (hop : ∀ e,B e (U e v)=a • U e (w e))
    (transfer : ∀ (e s : ℝ),s∈Ioo 0 T →
      ⟪pair,cfc (inverseHeat (T-s)) (U e*U e) (w e)⟫ =
        ((exp (-(T-s)/a)*slabWeight m T s*(∫ x,exp (-(e^2*cellTimedCost b (s,x)))
          ∂((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))):ℝ):ℂ)) :
    let μ := neutralContinuousHopLaw m κ hT
    let L := fun u : ℝ => ∫ p,exp (-(u*cellTimedCost b p)) ∂μ
    let V := fun (e g : ℝ) => cfc (inverseHeat T) (formResolvent (U e) (B e) g) v
    ∀ e, HasDerivAt (fun g => ⟪pair,V e g⟫) ((-(exp (-T/a)*slabMass m T*L (e^2)):ℝ):ℂ) 0 ∧
      HasDerivAt (fun g => ⟪pair,V e g⟫ / ⟪v,V e g⟫) ((-(slabMass m T*L (e^2)):ℝ):ℂ) 0 := by
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  let K := Kernel.const ℝ ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))
  exact neutral_cell_hopping_derivative_of_transfer hT hm ha b K
    (fun e => ((neutral_continuous_charge_moments hT hk hm b).1 e).1)
    U B sU sB v pair w unit orth eigen hop transfer

end UV.SeamResummed

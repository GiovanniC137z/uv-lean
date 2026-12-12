import UV.SeamWeightedRadius
noncomputable section
namespace UV.SeamAngular
open Real MeasureTheory Set Filter ProbabilityTheory
open UV.OpticalPairVolume UV.SeamResummed UV.NeutralTipCharge UV.NeutralTipPair
open UV.CollarEigenmode UV.MovingChargedDepth UV.ContinueCollarHSIdentity
open UV.OpticalCurrentCone UV.NeutralTipMaxwell
open scoped ENNReal Topology

open private UV.OpticalPairVolume.prepared_weight_measure from UV.NeutralTipGroundKernel
open private UV.SeamResummed.hop_maps from UV.NeutralTipContinuousCharge
open private UV.SeamResummed.after_cost_measurable UV.SeamResummed.after_cost_bounds from UV.NeutralTipLatticePath

private theorem bounded_reweight {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    {w : ℝ → RadialHistory T → ℝ} (mw : Measurable (Function.uncurry w))
    {D : ℝ} (bw : ∀ s ∈ Icc 0 T, ∀ p, w s p ∈ Icc 0 D)
    {F : ℝ × NeutralHopSample T → ℝ} (h : Integrable F (neutralContinuousHopLaw m κ hT)) :
    Integrable F ((neutralContinuousHopLaw m κ hT).withDensity fun p => ENNReal.ofReal (markedPairDensity w p)) := by
  have md : Measurable (markedPairDensity w) := mw.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [integrable_withDensity_iff_integrable_smul' md.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply (h.norm.const_mul D).mono' (md.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul h.1)
  filter_upwards [marked_pair_bound hT hk hm bw] with p hp
  rw [norm_smul,ENNReal.toReal_ofReal hp.1,Real.norm_of_nonneg hp.1]
  exact mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)

private theorem mark_data {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m) :
    (∀ᵐ p ∂neutralContinuousHopLaw m κ hT, (timedHop p).1 ∈ Ioc 0 1) ∧
    ∀ (B : ℝ) (n : ℕ), Integrable (fun p => (B*(1+‖(timedHop p).2‖^3))^n)
      (neutralContinuousHopLaw m κ hT) := by
  letI := heat_step_probability hk
  letI := neutral_density_data.1
  have e := (UV.SeamResummed.hop_maps hT hk hm).1
  constructor
  · refine ae_of_ae_map (μ:=neutralContinuousHopLaw m κ hT) (p:=fun z => z.1 ∈ Ioc 0 1) measurable_timedHop.aemeasurable ?_
    rw [e]
    refine ae_of_ae_map (μ:=(quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ)) (p:=fun z => z ∈ Ioc 0 1) measurable_fst.aemeasurable ?_
    rw [Measure.map_fst_prod,measure_univ,one_smul,UV.OpticalPairVolume.prepared_weight_measure]
    exact (withDensity_absolutelyContinuous ..).ae_le (ae_restrict_mem measurableSet_Ioc)
  · intro B n
    let f := fun y : HeatStepSpace => (B*(1+‖y‖^3))^n
    have ip : Integrable f (heatStepLaw κ) := by
      rw [show f = fun y => B^n*((1+‖y‖^3)^n) from funext fun y => mul_pow ..]
      apply Integrable.const_mul _ _
      simp_rw [add_pow,one_pow,←pow_mul,mul_assoc]
      apply integrable_finset_sum
      intro k _
      simpa only [one_mul] using (heat_step_moments hk (3*(n-k))).mul_const (n.choose k:ℝ)
    have i := ip.comp_snd (quarticRadiusLaw neutralChargeDensity)
    rw [← e] at i
    exact (integrable_map_measure i.1 measurable_timedHop.aemeasurable).mp i

set_option maxHeartbeats 650000 in
/-- In the charged final preparation all squared-charge derivatives exist
at zero. Both summands use the same random path, time and lifted heat step. -/
theorem marked_pair_jet {T κ m j E : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    {u g : ℝ → ℝ} (hU : NormalizedDirichletMode j E u g)
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (w : ℝ → RadialHistory T → ℝ) (mw : Measurable (Function.uncurry w))
    {D : ℝ} (bw : ∀ s ∈ Icc 0 T, ∀ p, w s p ∈ Icc 0 D)
    (marg : ∀ s ∈ Ioo 0 T, ∀ H : ℝ → ℝ, Measurable H → ContinuousOn H (Ioc 0 1) →
      ∀ B, (∀ r, H r ∈ Icc 0 B) →
        (∫ p, H (p.val s) * w s p ∂neutralContinuousRadialLaw hT) =
          exp ((T-s)*(neutralFrequency^2-E)) *
            ∫ r, H r*(r^2*neutralProfile r)*u r ∂radialMeasure) (b : CellBasis) :
    let ν := (neutralContinuousHopLaw m κ hT).withDensity fun p => ENNReal.ofReal (markedPairDensity w p)
    let X := @cellTimedCost T b
    (∀ n : ℕ, Integrable (fun p => X p^n) ν) ∧
    (∀ n : ℕ, iteratedDerivWithin n (fun t : ℝ => ∫ p, exp (-(t*X p)) ∂ν) (Ici 0) 0 =
      (-1:ℝ)^n * ∫ p, X p^n ∂ν) := by
  intro ν X
  let A := reciprocalCell b
  let V := boxVolume b
  have hV : 0 < V := box_volume_pos b
  let W := Function.uncurry (latticeHeatChord A V) ∘ @timedHop T
  let G := @latticeCostAfter T A V
  have mwil : Measurable W := (lattice_heat_chord_measurable _ _).comp measurable_timedHop
  have mx : Measurable X := seam_physical_hop_cost_measurable hT.le _ _
  have hx : ∀ p, 0 ≤ X p := seam_physical_hop_cost_nonneg hT.le _ hV
  have hw0 (p) : 0 ≤ W p := lattice_heat_chord_nonneg _ hV _ _
  obtain ⟨_,hg⟩ := UV.SeamResummed.after_cost_bounds (T:=T) hT.le A hV
  obtain ⟨B,hB,upper⟩ := (lattice_chord_scaling A hV).1
  obtain ⟨hr,heat⟩ := mark_data hT hk hm
  have hr' : ∀ᵐ p ∂ν, (timedHop p).1 ∈ Ioc 0 1 := (withDensity_absolutelyContinuous ..).ae_le hr
  have wi (n : ℕ) : Integrable (fun p => W p^n) ν := by
    have i := marked_pair_inverse hT hk hm hU hmom w mw bw marg (n*2)
    have j := bounded_reweight hT hk hm mw bw (heat B (n*2))
    apply (i.add j).mono' (mwil.pow_const _).aestronglyMeasurable
    filter_upwards [hr'] with p hp
    rw [Real.norm_of_nonneg (pow_nonneg (hw0 p) _)]
    have a := sqrt_pos.mpr hp.1
    have est : W p ≤ (√(timedHop p).1)⁻¹*(B*(1+‖(timedHop p).2‖^3)) := by
      rw [←div_eq_inv_mul,le_div_iff₀ a,mul_comm (W p)]
      exact upper _ hp _
    apply (pow_le_pow_left₀ (hw0 p) est n).trans
    rw [mul_pow,Pi.add_apply,pow_mul,pow_mul]
    nlinarith [sq_nonneg (((√(timedHop p).1)⁻¹)^n - (B*(1+‖(timedHop p).2‖^3))^n)]
  have xi (n : ℕ) : Integrable (fun p => X p^n) ν := by
    have gi : Integrable (fun p => G p^n) ν :=
      bounded_reweight hT hk hm mw bw (seam_neutral_hop_coulomb_moments hT hk hm b n)
    apply (((wi n).add gi).const_mul ((2:ℝ)^(n-1))).mono' (mx.pow_const _).aestronglyMeasurable
    exact .of_forall fun p => (Real.norm_of_nonneg (pow_nonneg (hx p) _)).trans_le
      (add_pow_le (hw0 p) (hg p).1 n)
  exact ⟨xi,fun n => laplace_charge_jet_of_finite_moments ν mx hx (N:=n) (fun k _ => xi k) n le_rfl⟩

end UV.SeamAngular

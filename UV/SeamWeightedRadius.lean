import UV.ContinueSeamClockLimit

/-! The singular angular branch of the one-hop experiment. A bounded
transfer density controls the integrated Gauss cost. Only its marked
marginal is used to pay for the Wilson chord at the hopping time. -/
noncomputable section
namespace UV.SeamAngular
open Real MeasureTheory Set Filter ProbabilityTheory
open UV.OpticalPairVolume UV.SeamResummed UV.NeutralTipCharge UV.NeutralTipPair
open UV.CollarEigenmode UV.MovingChargedDepth UV.ContinueCollarHSIdentity
open UV.OpticalCurrentCone UV.NeutralTipMaxwell
open scoped ENNReal Topology

private theorem truncate_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f d : X → ℝ) (hf : Measurable f) (hd : Measurable d)
    (nn : ∀ x, 0 ≤ f x) (h : ∀ᵐ x ∂μ, 0 ≤ d x)
    (C : ℝ) (bound : ∀ n : ℕ,
      Integrable (fun x => min (f x) n * d x) μ ∧ (∫ x, min (f x) n * d x ∂μ) ≤ C) :
    Integrable f (μ.withDensity fun x => ENNReal.ofReal (d x)) := by
  rw [integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let F := fun (n : ℕ) x => ENNReal.ofReal (min (f x) n * d x)
  have mf (n) : Measurable (F n) := ((hf.min measurable_const).mul hd).ennreal_ofReal
  have top : (∫⁻ x, liminf (fun n => F n x) atTop ∂μ) ≤ ENNReal.ofReal C := by
    apply (lintegral_liminf_le mf).trans
    refine liminf_le_of_le (h:=?_)
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    apply hn.trans
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (bound n).1 (by
      filter_upwards [h] with x hx
      exact mul_nonneg (le_min (nn x) (Nat.cast_nonneg _)) hx)]
    exact ENNReal.ofReal_le_ofReal (bound n).2
  refine ⟨(hd.ennreal_ofReal.ennreal_toReal.smul hf).aestronglyMeasurable,?_⟩
  apply lt_of_le_of_lt _ (lt_of_le_of_lt top ENNReal.ofReal_lt_top)
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  have eq : (fun n => F n x) =ᶠ[atTop] fun _ => ENNReal.ofReal (f x * d x) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn
    exact congrArg ENNReal.ofReal (congrArg (· * d x) (min_eq_left hn))
  rw [liminf_congr eq,liminf_const,ENNReal.toReal_ofReal hx,smul_eq_mul,
    ← ofReal_norm_eq_enorm,Real.norm_of_nonneg (mul_nonneg hx (nn x)),mul_comm]

private theorem marked_mixed_bound {j E : ℝ} {u g : ℝ → ℝ}
    (hU : NormalizedDirichletMode j E u g)
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ → ℝ, Measurable H → (∀ r, H r ∈ Icc 0 (((√r)⁻¹)^n)) →
      (∫ r, H r*(r^2*neutralProfile r)*u r ∂radialMeasure) ≤ C := by
  let A := fun r : ℝ => ((√r)⁻¹)^n * |r^2*neutralProfile r*u r|
  have ha : Integrable A radialMeasure := by
    rw [radial_measure_eq_open]
    apply (seam_pair_mixed_ground_moments hU hmom n).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 := hr.1
    have eq : ((√r)⁻¹)^n = r^(-(n:ℝ)/2) := by
      rw [sqrt_eq_rpow,← rpow_neg hr0.le,← rpow_natCast (r^(-(1/2:ℝ))) n,←rpow_mul hr0.le]
      congr 1
      ring
    unfold A
    simp only [eq,abs_mul,abs_div,abs_of_nonneg (sq_nonneg r)]
    field_simp [hr0.ne']
  refine ⟨∫ r,A r ∂radialMeasure,integral_nonneg (fun r => by dsimp [A]; positivity),?_⟩
  intro H mH hH
  have hu := (hU.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ:=volume) measurableSet_Ioc
  have bd (r) : ‖H r*(r^2*neutralProfile r)*u r‖ ≤ A r := by
    rw [mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hH r).1]
    exact mul_le_mul_of_nonneg_right (hH r).2 (abs_nonneg _)
  have hi := ha.mono' ((mH.mul ((measurable_id.pow_const 2).mul
    neutral_profile_normalized.1)).aestronglyMeasurable.mul hu) (.of_forall bd)
  exact (integral_mono hi ha fun r => (le_abs_self _).trans (bd r))


def markedPairDensity {T : ℝ} (w : ℝ → RadialHistory T → ℝ) (p : ℝ × NeutralHopSample T) :=
  w p.1 p.2.1

theorem marked_pair_bound {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    {w : ℝ → RadialHistory T → ℝ} {D : ℝ} (bw : ∀ s ∈ Icc 0 T, ∀ p, w s p ∈ Icc 0 D) :
    ∀ᵐ z ∂neutralContinuousHopLaw m κ hT, markedPairDensity w z ∈ Icc 0 D := by
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := slab_time_probability hm hT
  have hf : (neutralContinuousHopLaw m κ hT).map Prod.fst = slabTimeLaw m T :=
    Measure.fst_compProd _ _
  have hs := ae_slab_time hm hT
  rw [← hf] at hs
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hs] with p hp
  exact bw _ ⟨hp.1.le,hp.2⟩ _

set_option maxHeartbeats 600000 in
/-- Every inverse half power at the *marked* radius is integrable.
The first projection is the same random hopping time as in the transfer. -/
theorem marked_pair_inverse {T κ m j E : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    {u g : ℝ → ℝ} (hU : NormalizedDirichletMode j E u g)
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (w : ℝ → RadialHistory T → ℝ) (mw : Measurable (Function.uncurry w))
    {D : ℝ} (bw : ∀ s ∈ Icc 0 T, ∀ p, w s p ∈ Icc 0 D)
    (marg : ∀ s ∈ Ioo 0 T, ∀ H : ℝ → ℝ, Measurable H → ContinuousOn H (Ioc 0 1) →
      ∀ B, (∀ r, H r ∈ Icc 0 B) →
        (∫ p, H (p.val s) * w s p ∂neutralContinuousRadialLaw hT) =
          exp ((T-s)*(neutralFrequency^2-E)) *
            ∫ r, H r*(r^2*neutralProfile r)*u r ∂radialMeasure) (n : ℕ) :
    Integrable (fun p => ((√(timedHop p).1)⁻¹)^n)
      ((neutralContinuousHopLaw m κ hT).withDensity fun p => ENNReal.ofReal (markedPairDensity w p)) := by
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := slab_time_probability hm hT
  letI := neutral_continuous_hop_probability hT hk hm
  let f := fun r : ℝ => ((√r)⁻¹)^n
  have mf : Measurable f := by unfold f; fun_prop
  have md : Measurable (markedPairDensity w) := mw.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  obtain ⟨C,hC,hb⟩ := marked_mixed_bound hU hmom n
  let K := exp (T*|neutralFrequency^2-E|)*C
  have bounds := marked_pair_bound hT hk hm bw
  refine truncate_integrable (fun p => f (timedHop p).1) _ (mf.comp (measurable_timedHop.fst))
    md (fun _ => by dsimp [f]; positivity) (bounds.mono fun _ h => h.1) K ?_
  intro k
  let H := fun r => min (f r) (k:ℝ)
  have mH : Measurable H := mf.min measurable_const
  have nh (r) : 0 ≤ H r := le_min (by dsimp [f]; positivity) (by positivity)
  have hc : ContinuousOn H (Ioc 0 1) := by
    intro r hr
    apply ContinuousAt.continuousWithinAt
    exact (((Real.continuous_sqrt.continuousAt.inv₀ (sqrt_pos.mpr hr.1).ne').pow n).min
      (continuousAt_const (y:=(k:ℝ))))
  let F := fun p : ℝ × NeutralHopSample T => H (timedHop p).1 * markedPairDensity w p
  have iF : Integrable F (neutralContinuousHopLaw m κ hT) := by
    apply Integrable.of_bound ((mH.comp measurable_timedHop.fst).mul md).aestronglyMeasurable
      ((k:ℝ)*D)
    filter_upwards [bounds] with p h
    rw [Function.comp_apply,Real.norm_of_nonneg (mul_nonneg (nh _) h.1)]
    exact mul_le_mul (min_le_right _ _) h.2 h.1 (by positivity)
  refine ⟨iF,?_⟩
  change (∫ p,F p ∂neutralContinuousHopLaw m κ hT) ≤ K
  rw [neutralContinuousHopLaw,Measure.compProd_const] at iF ⊢
  rw [integral_prod _ iF]
  have hs : ∀ᵐ s ∂slabTimeLaw m T, s ∈ Ioo 0 T := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine (integral_mono_ae iF.integral_prod_left (integrable_const K) ?_).trans_eq (by simp)
  filter_upwards [hs] with s hs'
  change (∫ y, (fun p : RadialHistory T => H (p.val s) * w s p) y.1
    ∂(neutralContinuousRadialLaw hT).prod (heatStepLaw κ)) ≤ K
  rw [integral_fun_fst (fun p : RadialHistory T => H (p.val s) * w s p),show (heatStepLaw κ).real univ = 1 by simp,one_smul, marg s hs' H mH hc k (fun r => ⟨nh r,min_le_right _ _⟩)]
  apply (mul_le_mul_of_nonneg_left (hb H mH (fun r => ⟨nh r,min_le_left _ _⟩)) (exp_pos _).le).trans
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (le_abs_self (neutralFrequency^2-E)) (sub_nonneg.mpr hs'.2.le)).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ hs'.1.le) (abs_nonneg _))
      : (T-s)*(neutralFrequency^2-E) ≤ T*|neutralFrequency^2-E|)) hC

end UV.SeamAngular

import UV.ClosedFinishSlice
import UV.ClosedFinishFinite

/-! The two obstructing moments on the actual moving ground law,
including all windings, the full transverse covariance and both
charge self-energies. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

open private floor_limit floor_measurable from UV.ClosedReturnHistory

variable {T d κ m : ℝ}

private theorem early_pullback {a u s t : ℝ} (hT : 0<T)
    (dom : (2:ℝ≥0∞)⁻¹ • (quarticRadiusLaw neutralChargeDensity).restrict (Ioo 0 a) ≤
      ((neutralContinuousRadialLaw hT).restrict {p|u≤p.val t}).map (fun p => p.val s))
    {F:ℝ→ℝ} (mF : Measurable F)
    (ok : Integrable (fun p:RadialHistory T => F (p.val s))
      ((neutralContinuousRadialLaw hT).restrict {p|u≤p.val t})) :
    IntegrableOn (fun r => r^4*neutralChargeDensity r*F r) (Ioo 0 a) := by
  have mr : Measurable (fun p:RadialHistory T => p.val s) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have i := ((integrable_map_measure mF.aestronglyMeasurable mr.aemeasurable).mpr ok).mono_measure dom
  rw [integrable_smul_measure (by simp) (by finiteness),quarticRadiusLaw,
    restrict_withDensity measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo 0 a ⊆ Ioi 0 from fun _ h => h.1)] at i
  have mD : Measurable (fun r:ℝ => r^4*neutralChargeDensity r) :=
    (measurable_id.pow_const 4).mul neutral_density_data.2.1
  apply ((integrable_withDensity_iff_integrable_smul' mD.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp i).congr
  apply ae_of_all
  intro r
  exact congrArg (fun x:ℝ => x*F r)
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity : 0≤r^4) (neutral_density_data.2.2.1 r)))

set_option maxHeartbeats 800000 in
private theorem slice_transfer (hT : 0<T) (hd : 0<d) (hk : 0<κ) (m : ℝ)
    (x y : Spatial) (hy : ‖y‖≤2) (s t a u : ℝ) (hs : s∈Icc 0 T) (ht : t∈Icc 0 T)
    (gap : s≤t) (hu : 0<u)
    (dom : (2:ℝ≥0∞)⁻¹ • (quarticRadiusLaw neutralChargeDensity).restrict (Ioo 0 a) ≤
      ((neutralContinuousRadialLaw hT).restrict {p|u≤p.val t}).map (fun p => p.val s))
    (W:ℝ→ℝ) (mW : Measurable W) (n : ℕ)
    (ok : Integrable (fun p:RadialHistory T =>
      let q:ReturnHistory T := (((s,t),p),(0,x,y))
      returnWeight κ m d q * (W (p.val s)*returnCost d q^n)) (neutralContinuousRadialLaw hT)) :
    IntegrableOn (fun r => r^4*neutralChargeDensity r*(W r*(endpointFloor d u r y)^n)) (Ioo 0 a) := by
  let Q (p:RadialHistory T) : ReturnHistory T := (((s,t),p),(0,x,y))
  let H (r:ℝ) := endpointFloor d u r y
  have mH : Measurable H :=
    (floor_measurable (u₀:=u) hd (xy:=fun _:Unit => (x,y)) measurable_const).comp
      (measurable_const (a:=()).prodMk measurable_id)
  obtain ⟨c,hc,lb⟩ := two_lifts_lower hk hu 2
  let C := exp (-(2*m*(t-s)))*c
  have hC : 0<C := by unfold C;positivity
  have mF := mW.mul (mH.pow_const n)
  apply early_pullback hT dom mF
  have ms : Measurable (fun p:RadialHistory T => p.val s) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have mt : Measurable (fun p:RadialHistory T => p.val t) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  apply ((ok.mono_measure Measure.restrict_le_self).norm.const_mul C⁻¹).mono'
    (mF.comp ms).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const mt),
    ae_restrict_of_ae (neutral_continuous_radial_wall hT)] with p hp wall
  have e : firstR (Q p)∈Ioc (0:ℝ) 1 := ⟨p.property s hs,wall _ hs⟩
  have l : lastR (Q p)∈Icc u 1 := ⟨hp,wall _ ht⟩
  have h0 : 0≤H (p.val s) := le_max_left ..
  have lower : H (p.val s) ≤ returnCost d (Q p) := return_cost_floor hd hu (Q p) rfl gap e l
  have q0 : lastLift d (Q p) = -(sqrt (firstR (Q p)) • y) := by
    simp [Q,lastLift,orderedHopLattice,firstLift]
    rfl
  have lowW : C≤returnWeight κ m d (Q p) := by
    have q := lb _ l _ e y hy
    rw [rescaled_lift_density hk e.1] at q
    rw [returnWeight,q0,mul_assoc]
    exact mul_le_mul_of_nonneg_left q (exp_pos _).le
  change ‖W (p.val s)*H (p.val s)^n‖ ≤ C⁻¹*‖returnWeight κ m d (Q p)*(W (p.val s)*returnCost d (Q p)^n)‖
  rw [le_inv_mul_iff₀ hC,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,
    Real.norm_of_nonneg h0,Real.norm_of_nonneg (h0.trans lower),Real.norm_of_nonneg (hC.le.trans lowW)]
  gcongr
  exact return_weight_nonneg ..

private theorem divergent_slice {a u : ℝ} (hd : 0<d) (ha : 0<a) (b : TransverseMode d)
    (x y : Spatial) (vis : (x,y)∈probeRegion b) :
    let Y := fun r => endpointFloor d u r y
    ¬ IntegrableOn (fun r => r^4*neutralChargeDensity r*Y r^10) (Ioo 0 a) ∧
    ¬ IntegrableOn (fun r => r^4*neutralChargeDensity r*(measuredChord b x y r)^2*Y r^12) (Ioo 0 a) := by
  intro Y
  have h : y≠0 := by intro e; simp [probeRegion,e] at vis
  have n := norm_pos_iff.mpr h
  exact separated_radial_moments ha b x y vis Y (show 0<‖y‖/(64*π) by positivity)
    (((floor_limit hd u y).eventually_const_lt
      (div_lt_div_of_pos_left n (by positivity : 0<32*π) (by linarith [Real.pi_pos] : 32*π<64*π))).mono
        fun _ e => e.le)

/-- Vacuum and measured moments on the full two-hop law, with a
moving radius and a transverse mode of unit polarization. -/
theorem return_divergent_moments (hT : 0<T) (hd : 0<d) (hk : 0<κ) (m : ℝ) (b : TransverseMode d) :
    ¬ Integrable (fun q => returnCost d q^10) (returnLaw hT d κ m) ∧
    ¬ Integrable (fun q => returnReadout hT b q^2*returnCost d q^12) (returnLaw hT d κ m) := by
  obtain ⟨a,ha,u,hu,dom⟩ := neutral_radial_pair_lower hT (show 0<T/8 by positivity)
  constructor <;> intro ok
  · obtain ⟨x,y,vis,hy,s,t,hs,ht,gap,_,_,i⟩ := selected_return_slice hT hd κ m b _ ok
    have j := slice_transfer hT hd hk m x y hy s t a u hs ht (by linarith) hu
      (dom s hs t ht gap) (fun _ => 1) measurable_const 10 (by simpa only [one_mul] using i)
    exact (divergent_slice (u:=u) hd ha b x y vis).1 (by simpa only [one_mul] using j)
  · obtain ⟨x,y,vis,hy,s,t,hs,ht,gap,E,L,i⟩ := selected_return_slice hT hd κ m b _ ok
    have mp : Measurable (fun r:ℝ => measuredChord b x y r) := by
      simpa only [Function.comp_def,id_eq] using
        (measured_chord_continuous b).measurable.comp ((measurable_const (a:=(x,y))).prodMk (measurable_id (α:=ℝ)))
    simp only [returnReadout,E,L,zero_mul,one_mul,add_zero] at i
    have j := slice_transfer hT hd hk m x y hy s t a u hs ht (by linarith) hu
      (dom s hs t ht gap) _ (mp.pow_const 2) 12 i
    exact (divergent_slice (u:=u) hd ha b x y vis).2 (by simpa only [mul_assoc] using j)

end UV.ClosedReturn

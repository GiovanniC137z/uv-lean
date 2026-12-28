import UV.ExchangeDepthCrossFubini
import UV.ExchangeDepthSpatialMass
import UV.ExchangeDepthCrossTerm

/-! The unmarked and any probe-only crossed measures are finite on the whole slab. Spatial averaging uses one endpoint marginal. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

attribute [local instance] Real.fact_zero_lt_one
open UV.OpticalCurrentCone
variable {L : ℝ}

theorem probe_cap (hT : 0<T) (L : ℝ) (B : SlabProbe T) (flip : Bool) (q : Cross T) :
    |crossedProbe hT L B flip q|≤‖B‖*length4 (step L q) := by
  unfold crossedProbe length4
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => probe_chord_bound ..)

theorem weight_cap (hm : 0<m) (L κ : ℝ) (ℓ : ℤ) (flip : Bool)
    {q : Cross T} (hq : q∈ordered T) : crossedWeight L κ m ℓ flip q ≤ spatial L κ flip q := by
  have h := hq.2.1
  have p : 0≤massTime q := by unfold massTime; linarith only [h 0,h 1,h 2]
  have e : 0≤crossedAng q := by rw [crossedAng_eq hq]; exact ang_nn ..
  exact mul_le_of_le_one_left (spatial_nn ..) (mul_le_one₀
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (exp_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

theorem mass_major (hT : 0<T) (hk : 0<κ) (hm : 0<m) (L : ℝ)
    (ℓ : ℤ) (B : SlabProbe T) (flip : Bool) (j : ℕ) {q : Cross T} (hq : q∈ordered T)
    (hu : ∀ i,depth flip q i∈Ioc (0:ℝ) 1) :
    ‖crossedTerm hT L κ m ℓ B flip 0 j q‖ ≤
      ((‖B‖^j*heatC κ j)*(depth flip q 3)^(-(3/2):ℝ))*markBudget κ L (depth flip q) q.2.2 := by
  rw [crossedTerm,pow_zero,mul_one,norm_mul,Real.norm_of_nonneg (crossedWeight_nn ..),
    norm_pow,Real.norm_eq_abs]
  have l := pow_le_pow_left₀ (abs_nonneg _) (probe_cap hT L B flip q) j
  refine (mul_le_mul (weight_cap hm L κ ℓ flip hq) l (by positivity) (spatial_nn ..)).trans ?_
  rw [mul_pow]
  calc
    _ = ‖B‖^j*(length4 (step L q)^j*spatial L κ flip q) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (heat_triangle hk flip q hu j)
      (pow_nonneg (norm_nonneg B) _)).trans_eq (by ring)

theorem integrated_marks (hT : 0<T) (hk : 0<κ) (hm : 0<m) (hL : 0<L)
    (ℓ : ℤ) (B : SlabProbe T) (flip : Bool) (j : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ s g,chart T s g → ∀ᵐ p ∂neutralContinuousRadialLaw hT,
      (∫⁻ w,ENNReal.ofReal ‖crossedTerm hT L κ m ℓ B flip 0 j (packCross s g p w)‖ ∂crossMarksLaw L)
        ≤ ENNReal.ofReal (A*((depth flip (packCross s g p 0) 3)^(-(3/2):ℝ))) := by
  obtain ⟨M,hM,h⟩ := mark_mass hk hL
  let K := ‖B‖^j*heatC κ j
  have k : 0≤K := mul_nonneg (by positivity) (heatC_pos hk _).le
  refine ⟨K*M,mul_nonneg k hM,?_⟩
  intro s g hg
  filter_upwards [neutral_continuous_radial_wall hT] with p hp
  let u := depth flip (packCross s g p 0)
  have ok (w : CrossMarks) : packCross s g p w ∈ ordered T := hg
  have hu (i) : u i∈Ioc (0:ℝ) 1 :=
    ⟨p.property _ (times_valid (ok 0) flip i),hp _ (times_valid (ok 0) flip i)⟩
  obtain ⟨iH,mass⟩ := h u (fun i => (hu i).1)
  let C := K*(u 3)^(-(3/2):ℝ)
  have c : 0≤C := mul_nonneg k (rpow_nonneg (hu 3).1.le _)
  calc
    _ ≤ ∫⁻ w,ENNReal.ofReal (C*markBudget κ L u w) ∂crossMarksLaw L :=
      lintegral_mono fun w => ENNReal.ofReal_le_ofReal (mass_major hT hk hm L ℓ B flip j (ok w) hu)
    _ = _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal (iH.const_mul C)
        (.of_forall fun _ => mul_nonneg c (markBudget_nn ..)),integral_const_mul,mass]
      exact congrArg ENNReal.ofReal (by dsimp only [C,u];ring)

theorem crossed_probe_integrable (hT : 0<T) (hk : 0<κ) (hm : 0<m) (hL : 0<L)
    (ℓ : ℤ) (B : SlabProbe T) (flip : Bool) (j : ℕ) :
    Integrable (crossedTerm hT L κ m ℓ B flip 0 j) (crossLaw hT L) := by
  obtain ⟨A,_,h⟩ := integrated_marks hT hk hm hL ℓ B flip j
  have mt := crossedTerm_meas hT L κ m ℓ B flip 0 j
  let f := fun r : ℝ => A*r^(-(3/2):ℝ)
  have mf : Measurable f := by unfold f; fun_prop
  have i : Integrable f (quarticRadiusLaw neutralChargeDensity) :=
    (exchange_stationary_inverse (q:=3/2) (by norm_num)).const_mul A
  refine ⟨mt.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [←ofReal_norm_eq_enorm]
  apply cross_finite hT L mt.norm.ennreal_ofReal (M:=∫⁻ r,ENNReal.ofReal (f r)
    ∂quarticRadiusLaw neutralChargeDensity) ((lintegral_ofReal_le_lintegral_enorm _).trans_lt i.2).ne
  intro s g hg
  apply (lintegral_mono_ae (h s g hg)).trans
  let p₀ : RadialHistory T := ⟨ContinuousMap.const ℝ 1,fun _ _ => zero_lt_one⟩
  let t := crossTime flip (packCross s g p₀ 0) 3
  rw [←neutral_continuous_radial_marginal hT t,
    lintegral_map mf.ennreal_ofReal (meas_read t)]
  exact le_rfl

end UV.BandExchange

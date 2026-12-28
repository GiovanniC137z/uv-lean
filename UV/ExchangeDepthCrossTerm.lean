import UV.ExchangeDepthCrossOccupy

/-! Positive magnitudes for the two crossed Wick contractions, before the common determinant sign and factorial. -/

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

def crossedCost (L : ℝ) (flip : Bool) (q : Cross T) :=
  crossedPhoton L flip q+crossedGauss L flip q

def crossedWeight (L κ m : ℝ) (ℓ : ℤ) (flip : Bool) (q : Cross T) :=
  exp (-(2*m*massTime q))*exp (-((ℓ:ℝ)^2*crossedAng q))*spatial L κ flip q

def crossedTerm (hT : 0<T) (L κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T)
    (flip : Bool) (n j : ℕ) (q : Cross T) :=
  crossedWeight L κ m ℓ flip q * crossedCost L flip q^n * crossedProbe hT L B flip q^j

theorem crossedCost_nn {L : ℝ} (hL : 0<L) (flip : Bool) (q : Cross T) : 0≤crossedCost L flip q :=
  add_nonneg (maxwell_nn (pow_pos hL 3) ..) (gaussAction_nn _ (pow_pos hL 3) ..)

theorem crossedWeight_nn (L κ m : ℝ) (ℓ : ℤ) (flip : Bool) (q : Cross T) :
    0≤crossedWeight L κ m ℓ flip q :=
  mul_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _)) (spatial_nn ..)

theorem crossedTerm_nn (hT : 0<T) {L : ℝ} (hL : 0<L) (κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T)
    (flip : Bool) (n j : ℕ) (hj : Even j) (q : Cross T) :
    0≤crossedTerm hT L κ m ℓ B flip n j q :=
  mul_nonneg (mul_nonneg (crossedWeight_nn ..) (pow_nonneg (crossedCost_nn hL ..) _)) (hj.pow_nonneg _)

theorem crossedCost_meas (L : ℝ) (flip : Bool) : Measurable (@crossedCost T L flip) :=
  (crossedPhoton_meas L flip).add (crossedGauss_meas L flip)

theorem crossedWeight_meas (L κ m : ℝ) (ℓ : ℤ) (flip : Bool) :
    Measurable (@crossedWeight T L κ m ℓ flip) := by
  unfold crossedWeight
  exact (((measurable_const.mul massTime_cont.measurable).neg.exp).mul
    (measurable_const.mul crossedAng_meas).neg.exp).mul (spatial_meas L κ flip)

theorem crossedTerm_meas (hT : 0<T) (L κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T) (flip : Bool) (n j : ℕ) :
    Measurable (crossedTerm hT L κ m ℓ B flip n j) :=
  ((crossedWeight_meas L κ m ℓ flip).mul ((crossedCost_meas L flip).pow_const n)).mul
    ((crossedProbe_meas hT L B flip).pow_const j)

theorem mass_cap {q : Cross T} (hq : q∈ordered T) (hm : 0<m) :
    exp (-(4*m*T)) ≤ exp (-(2*m*massTime q)) := by
  have h : massTime q ≤ 2*T := by
    have e := hq.2.2
    unfold massTime
    unfold stopAt third second at e
    linarith only [e,hq.1,hq.2.1 0,hq.2.1 2]
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hm.le]

theorem crossed_clock_floor {q : Cross T} (hq : q∈ordered T) {ρ : ℝ} (p : 0<ρ)
    (short : stopAt q-beginAt q≤6*ρ^8) (ℓ : ℤ)
    (ok : ∀ v∈Icc (beginAt q) (stopAt q),(path q).val v∈Icc (ρ/2) (2*ρ)) :
    exp (-6144*(ℓ:ℝ)^2) ≤ exp (-((ℓ:ℝ)^2 * crossedAng q)) := by
  obtain ⟨a,b,c⟩ := chronological hq
  have sl := a.trans (b.trans c)
  have m : Measurable (countCross q) := countCross_meas.comp (measurable_prodMk_left (x:=q))
  rw [←neg_mul]
  apply exchange_angular_lower ℓ p sl.le short (path q).val (countCross q)
    (path q).val.continuous.measurable m
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ⟨(ok t (Ioc_subset_Icc_self ht)).1,count_cap q t⟩

end UV.BandExchange

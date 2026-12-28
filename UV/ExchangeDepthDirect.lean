import UV.ExchangeDepthTwinProbe

/-! Absolute direct terms at every electric order, every number of marks and each chronological restriction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ}

def dirWeight (d κ m : ℝ) (ℓ : ℤ) (q : Twin T) :=
  returnWeight κ m d (left q)*returnWeight κ m d (right q) * exp (-((ℓ:ℝ)^2 * bothAng q))
def dirTerm (hT : 0<T) (d κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T) (n j : ℕ) (q : Twin T) :=
  dirWeight d κ m ℓ q * twinCost d q^n * twinRead hT d B q^j

theorem dirWeight_nn (d κ m : ℝ) (ℓ : ℤ) (q : Twin T) : 0≤dirWeight d κ m ℓ q :=
  mul_nonneg (mul_nonneg (return_weight_nonneg ..) (return_weight_nonneg ..)) (exp_nonneg _)

theorem dirWeight_meas (d κ m : ℝ) (ℓ : ℤ) : Measurable (@dirWeight T d κ m ℓ) := by
  have ma : Measurable (@bothAng T) := meas_ang (N:=pairCount) measurable_fst.snd pairCount_meas
  exact (((return_weight_measurable _ _ _).comp left_meas).mul
    ((return_weight_measurable _ _ _).comp right_meas)).mul (measurable_const.mul ma).neg.exp

theorem dirTerm_meas (hT : 0<T) (d κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T) (n j : ℕ) :
    Measurable (dirTerm hT d κ m ℓ B n j) :=
  ((dirWeight_meas d κ m ℓ).mul ((twinCost_meas d).pow_const n)).mul ((twinRead_meas hT d B).pow_const j)

theorem direct_major (hT : 0<T) (hd : 0<d) (κ m : ℝ) (ℓ : ℤ)
    (B : SlabProbe T) (n j : ℕ) (q : Twin T) (hq : valid q) :
    ‖dirTerm hT d κ m ℓ B n j q‖ ≤
      (4^n*(2*‖B‖)^j) * (factor d κ m ((ℓ:ℝ)^2) (n+j) (left q) *
        factor d κ m ((ℓ:ℝ)^2) (n+j) (right q)) := by
  let a := (ℓ:ℝ)^2
  let w := fun x : ReturnHistory T => returnWeight κ m d x * exp (-(a*oneAction x))
  have cap : dirWeight d κ m ℓ q ≤ w (left q)*w (right q) := by
    have b : -(a*bothAng q) ≤ -(a*oneAction (left q)) + -(a*oneAction (right q)) := by
      linarith only [mul_le_mul_of_nonneg_left (both_lower q hq) (show 0≤a from sq_nonneg _)]
    have h := exp_le_exp.mpr b
    rw [exp_add] at h
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (return_weight_nonneg κ m d (left q))
      (return_weight_nonneg κ m d (right q)))).trans_eq (by unfold w; ring)
  have hn := twinCost_nn hd q
  have p := dirWeight_nn d κ m ℓ q
  unfold dirTerm
  rw [norm_mul,norm_mul,Real.norm_of_nonneg p,norm_pow,Real.norm_of_nonneg hn,norm_pow,Real.norm_eq_abs]
  apply (mul_le_mul (mul_le_mul cap (pow_le_pow_left₀ hn (twinCost_cap hd q hq) n)
    (pow_nonneg hn n) (p.trans cap)) (pow_le_pow_left₀ (abs_nonneg _) (twinRead_cap hT hd B q) j)
    (pow_nonneg (abs_nonneg _) _) (mul_nonneg (p.trans cap)
      ((pow_nonneg hn n).trans (pow_le_pow_left₀ hn (twinCost_cap hd q hq) n)))).trans_eq
  dsimp only [factor,w,oneAction,a]
  ring

theorem direct_integrable (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    {ℓ : ℤ} (hl : ℓ≠0) (B : SlabProbe T) (n j : ℕ) :
    Integrable (dirTerm hT d κ m ℓ B n j) (twinLaw hT d) := by
  apply ((twin_envelope hT hd hk hm hl (n+j)).const_mul (4^n*(2*‖B‖)^j)).mono'
    (dirTerm_meas ..).aestronglyMeasurable
  exact (twin_valid hT d).mono (direct_major hT hd κ m ℓ B n j)

theorem direct_restrict (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    {ℓ : ℤ} (hl : ℓ≠0) (B : SlabProbe T) (n j : ℕ) (S : Set (Twin T)) :
    IntegrableOn (dirTerm hT d κ m ℓ B n j) S (twinLaw hT d) :=
  (direct_integrable hT hd hk hm hl B n j).integrableOn

end UV.BandExchange

import UV.ExchangeDepthTwinBound
import UV.ExchangeDepthDirect

/-! Integrability before any angular damping. This bound permits taking the radial slicing limit after integrating times and spatial data. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def noAngle (d κ m : ℝ) (q : Twin T) :=
  returnWeight κ m d (left q)*returnWeight κ m d (right q)

theorem bare_envelope (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m) :
    Integrable (noAngle d κ m) (twinLaw hT d) := by
  obtain ⟨_,_,hH⟩ := square_majorant hT zero_lt_one 0
  obtain ⟨G,iG,g⟩ := factor_bound (T:=T) hd hk hm 0 0
  let H := fun q : SwitchRadial T => 1+q.2.val q.1.2 ^ (-(9/2):ℝ)
  have iH : Integrable H (switchLaw hT) := by
    haveI := neutral_continuous_radial_probability hT
    exact (integrable_const (1:ℝ)).add (end_moment hT)
  have mf := return_weight_measurable κ m d (T:=T)
  apply (((radLifts hT).1 H iH).mul_prod (iG.mul_prod iG)).mono'
    (((mf.comp left_meas).mul (mf.comp right_meas)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((radLifts hT).2 _ hH)] with q hq
  obtain ⟨⟨s₀,w₀,R₀,c₀,_⟩,s₁,w₁,R₁,c₁,_⟩ := hq
  obtain ⟨p₀,t₀⟩ := g (left q) s₀ w₀ R₀ c₀
  obtain ⟨p₁,t₁⟩ := g (right q) s₁ w₁ R₁ c₁
  let U := (leftRad q.1).2.val (leftRad q.1).1.2
  let V := (rightRad q.1).2.val (rightRad q.1).1.2
  have sq (a : SwitchRadial T) (ha : a.1∈returnTimes T) :
      ((a.2.val a.1.2)⁻¹^2)^2 ≤ H a := by
    have p := a.2.property _ (switch_times ha).2
    unfold H
    rw [←pow_mul,inv_pow,←Real.rpow_natCast,←Real.rpow_neg p.le]
    rcases le_total (a.2.val a.1.2) 1 with h|h
    · apply le_add_of_nonneg_of_le zero_le_one
      exact Real.rpow_le_rpow_of_exponent_ge p h (by norm_num)
    · apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg p.le _)
      exact Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have major : U⁻¹^2*V⁻¹^2 ≤ H (leftRad q.1)+H (rightRad q.1) := by
    have a : (U⁻¹^2)^2 ≤ H (leftRad q.1) := sq _ s₀
    have b : (V⁻¹^2)^2 ≤ H (rightRad q.1) := sq _ s₁
    nlinarith only [a,b,sq_nonneg (U⁻¹^2-V⁻¹^2),sq_nonneg (U⁻¹^2),sq_nonneg (V⁻¹^2)]
  simp only [factor,strength,zero_mul,neg_zero,Real.exp_zero,pow_zero,mul_one] at t₀ t₁
  have u := return_weight_nonneg κ m d (left q)
  have v := return_weight_nonneg κ m d (right q)
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (mul_nonneg u v)]
  calc
    _ ≤ G (left q).2*U⁻¹^2 * (G (right q).2*V⁻¹^2) := mul_le_mul t₀ t₁ v (u.trans t₀)
    _ = U⁻¹^2*V⁻¹^2 * (G (left q).2 * G (right q).2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right major (mul_nonneg p₀ p₁)

end UV.BandExchange

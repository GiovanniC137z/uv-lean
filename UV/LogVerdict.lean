import UV.LogIntegrability
import UV.LogDensity
import UV.ConformalGroundDensity

/-! Classification with no asymptotic hypothesis on the free determinant or the ground mode. At equality the positive logarithmic term forces divergence. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



open UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile source_profile_positive)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.CollarEigenmode (RealRadialL2)
open UV.HeatLinkGround (charge charge_ge_one)
open UV.ChargedBridge (AngularCharge)
variable {w f g : ℝ → ℝ} {b : NormalReciprocalBasis} {q c β : ℝ}

theorem below {N : ℝ} (hw : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<w r)
    (hz : Tendsto (corrected N q w f a) (𝓝[>] 0) (𝓝 0))
    (h : ∃ δ : ℝ, 0<δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      δ/r^2 ≤ 2*q*time f a r - radialVacuumLog b m κ r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), inserted b m κ N w r≤1 := by
  obtain ⟨δ,hd,h⟩ := h
  filter_upwards [self_mem_nhdsWithin,hw,h,hz.eventually_le_const hd] with r (hr : 0<r) h1 h2 h3
  rw [inserted,←exp_log h1, rpow_def_of_pos hr,←exp_add,←exp_add,exp_le_one_iff]
  unfold corrected at h3
  rw [←le_div_iff₀' (by positivity)] at h3
  linarith only [h2,h3]

theorem above (hw : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<w r)
    (hz : Tendsto (corrected (-1) q w f a) (𝓝[>] 0) (𝓝 0))
    (h : ∃ δ : ℝ, 0<δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      δ/r^2 ≤ radialVacuumLog b m κ r - 2*q*time f a r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r^(-1:ℝ) ≤ inserted b m κ 0 w r := by
  obtain ⟨δ,hd,h⟩ := h
  filter_upwards [self_mem_nhdsWithin,hw,h,hz.eventually_const_le (neg_lt_zero.mpr hd)]
    with r (hr : 0<r) h1 h2 h3
  rw [inserted,←exp_log h1,rpow_def_of_pos hr,rpow_def_of_pos hr,←exp_add,←exp_add,exp_le_exp]
  unfold corrected at h3
  rw [←div_le_iff₀' (by positivity),neg_div] at h3
  linarith only [h2,h3]

theorem verdict (hm : 0<m) (hk : 0<κ) (hc : 0<c) (hb : 1<β)
    (h : f =ᶠ[𝓝[>] (0:ℝ)] cusp c β) (D : SourceFiniteCurvatureProfile f g)
    (J : AngularCharge) (b : NormalReciprocalBasis) :
    let q := charge J
    let A := radialOperator D q (zero_lt_one.trans_le (charge_ge_one J))
    let G := green D q (zero_lt_one.trans_le (charge_ge_one J))
    ∃ (w : ℝ → ℝ) (x : A.domain), ‖(x:RealRadialL2)‖=1 ∧
      A x=‖G‖⁻¹ • (x:RealRadialL2) ∧
      (∀ y : A.domain, ‖G‖⁻¹*‖(y:RealRadialL2)‖^2 ≤ inner ℝ (A y) (y:RealRadialL2)) ∧
      (∀ᵐ r ∂radialMeasure,(x:RealRadialL2) r^2=w r) ∧
      (∫ r,w r ∂radialMeasure)=1 ∧
      (Integrable (inserted b m κ 0 w) radialMeasure ↔ accepted (leading b κ) β (q/c)) ∧
      (accepted (leading b κ) β (q/c) → ∀ N : ℝ, 0≤N →
        Integrable (inserted b m κ N w) radialMeasure) := by
  intro q A G
  obtain ⟨a,ha,ht⟩ := reference hc h
  obtain ⟨ψ,x,hx,hs,he,hrep,hn,hlim⟩ := conformal_ground_density D J
  let w := fun r => f r*ψ r^2
  have hi : Integrable w radialMeasure := Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  have hw (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) : 0≤w r :=
    mul_nonneg (source_profile_positive D hr).le (sq_nonneg _)
  have hq : 0<q := zero_lt_one.trans_le (charge_ge_one J)
  obtain ⟨K,hK,hK'⟩ := hlim a ha
  obtain ⟨hw',hz⟩ := density_log hc h hK (w:=w) (a:=a) (q:=q) hK'
  have hf (h' : accepted (leading b κ) β (q/c)) (N : ℝ) (hN : 0≤N) :
      Integrable (inserted b m κ N w) radialMeasure :=
    rest hm hk hN hw hi (below hw' (hz N) (strict_accept hm hk hc hq hb ha ht h'))
  refine ⟨w,x,hx,hs,he,?_,hn,⟨?_,fun h' => hf h' 0 le_rfl⟩,hf⟩
  · filter_upwards [hrep,ae_restrict_mem measurableSet_Ioc] with r hr hu
    rw [hr,mul_pow,sq_sqrt (source_profile_positive D hu).le]
  intro h'
  by_contra hno
  exact fails (above hw' (hz (-1)) (strict_reject hm hk hc hq hb ha ht hno)) h'

end UV.LogProfile

import UV.FreeSharp
import UV.ConformalGroundDensity

/-! A normalized Friedrichs lowest state with the sharp density exponent at every nonzero angular charge. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

open UV.WeightedRadialSource
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.CollarEigenmode (RealRadialL2)
open UV.HeatLinkGround (charge charge_ge_one)
open UV.ChargedBridge (AngularCharge)

theorem density_sharp (H : normal C) (J : AngularCharge) :
    let D := best_admissible H
    let q := UV.HeatLinkGround.charge J
    let A := radialOperator D q (zero_lt_one.trans_le (charge_ge_one J))
    let G := green D q (zero_lt_one.trans_le (charge_ge_one J))
    ∃ (u : ℝ → ℝ) (x : A.domain) (K : ℝ),
      ‖(x:RealRadialL2)‖=1 ∧ A x=‖G‖⁻¹ • (x:RealRadialL2) ∧
      (∀ y : A.domain, ‖G‖⁻¹*‖(y:RealRadialL2)‖^2 ≤ inner ℝ (A y) (y:RealRadialL2)) ∧
      (∀ᵐ r ∂radialMeasure,(x:RealRadialL2) r=u r) ∧
      (∫ r,u r^2 ∂radialMeasure)=1 ∧ 0<K ∧
      Tendsto (fun r => u r^2/model C q r) (𝓝[>] 0) (𝓝 K) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),K/2*model C q r≤u r^2 ∧ u r^2≤2*K*model C q r := by
  intro D q A G
  obtain ⟨ψ,x,hx,hs,he,hrep,hn,h⟩ := conformal_ground_density D J
  obtain ⟨L,hl,ht⟩ := h (1/2) ⟨by norm_num,by norm_num⟩
  obtain ⟨K,hk,hk'⟩ := sharp_ratio (q:=q) (ψ:=ψ) H hl ht
  let u := fun r => √(best C r)*ψ r
  have same (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) : u r^2=best C r*ψ r^2 := by
    rw [show u r=√(best C r)*ψ r by rfl,mul_pow,Real.sq_sqrt (best_pos H hr).le]
  have hlim : Tendsto (fun r => u r^2/model C q r) (𝓝[>] 0) (𝓝 K) := by
    refine hk'.congr' ?_
    filter_upwards [inside] with r hr
    rw [same r hr]
  refine ⟨u,x,K,hx,hs,he,hrep,?_,hk,hlim,comparison hk hlim⟩
  refine Eq.trans (integral_congr_ae ?_) hn
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact same r hr

end UV.FreeSlope

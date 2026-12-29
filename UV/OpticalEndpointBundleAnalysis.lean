import UV.OpticalEndpointBundleWave

/-! The coefficient in the spatial fibre followed by the scalar carrier transform equals the Hilbert pairing with the product wave. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]

variable (f:AllStrength.Sample (ℝ × X)) (v:Lp ℂ 2 μ)

def spatialCoeff (t:ℝ) := ⟪v,(f.atX t).vec μ⟫

theorem spatial_integral (t:ℝ) : spatialCoeff μ f v t=∫ x,f.val (t,x)*conj (v x) ∂μ := by
  rw [spatialCoeff,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(f.atX t).rep μ] with x h
  rw [h,RCLike.inner_apply];rfl

theorem spatialCoeff_m : Measurable (spatialCoeff μ f v) := by
  have e:spatialCoeff μ f v=fun t=>∫ x,f.val (t,x)*conj (v x) ∂μ:=funext (spatial_integral μ f v)
  rw [e]
  exact (f.m.mul (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem spatial_cap (t:ℝ) :
    ‖spatialCoeff μ f v t‖≤f.C*(∫ x,‖v x‖ ∂μ) := by
  rw [spatial_integral,←integral_const_mul]
  apply norm_integral_le_of_norm_le (((Lp.memLp v).integrable (by norm_num)).norm.const_mul _)
  exact ae_of_all _ fun x=>by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (f.b _) (norm_nonneg _)

theorem wave_apply (ξ:ℝ) :
    ⟪M.probe μ v ξ,f.vec (M.spaceTime μ)⟫=intervalAmplitude 0 M.T (spatialCoeff μ f v) ξ := by
  rw [L2.inner_def]
  let ρ:=M.spaceTime μ
  let g:=(fun z:ℝ × X=>f.val z*conj (v z.2)*UV.openingFourierWave ξ z.1)
  have e:(fun z=>⟪M.probe μ v ξ z,f.vec ρ z⟫)=ᵐ[ρ]g:=by
    filter_upwards [M.probe_rep μ v ξ,f.rep ρ] with z a b
    simp only [g,RCLike.inner_apply,a,b,probeWave,map_mul,starRingEnd_self_apply]
    ring
  have c:Integrable g ρ:=(L2.integrable_inner (𝕜:=ℂ) _ _).congr e
  rw [integral_congr_ae e,integral_prod _ c,intervalAmplitude,
    intervalIntegral.integral_of_le M.ht.le]
  apply integral_congr_ae
  refine ae_of_all _ fun t=>?_
  dsimp only [g]
  rw [integral_mul_const,spatial_integral]

end Model

end UV.OpticalMoment

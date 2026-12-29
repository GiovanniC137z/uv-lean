import UV.NeutralTipHeatIncrement
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Scalar spectral measure of a bounded positive inverse from real continuous functional calculus and the Riesz representation theorem. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

open scoped CompactlySupported

variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)
def state (u:X) : C_c(↥(spectrum ℝ A),ℝ) →ₚ[ℝ] ℝ := by
  let reprOp := cfcHom (R:=ℝ) a
  let L : C_c(↥(spectrum ℝ A),ℝ) →ₗ[ℝ] ℝ :=
    {toFun:=fun f=>⟪u,reprOp f.toContinuousMap u⟫.re
     map_add':=fun f g=>by
       change ⟪u,reprOp (f.toContinuousMap+g.toContinuousMap) u⟫.re=_
       rw [map_add,add_apply,inner_add_right,Complex.add_re]
     map_smul':=fun c f=>by
       change ⟪u,reprOp (c • f.toContinuousMap) u⟫.re=_
       rw [map_smul,smul_apply,←Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul];rfl}
  apply PositiveLinearMap.mk₀ L
  intro f hf
  let g:C(↥(spectrum ℝ A),ℝ):=⟨fun x=>√(f x),Real.continuous_sqrt.comp f.continuous⟩
  have he:f.toContinuousMap = star g * g:=by
    ext x
    exact (Real.mul_self_sqrt (hf x)).symm
  change 0≤⟪u,reprOp f.toContinuousMap u⟫.re
  rw [he,map_mul,map_star]
  change 0≤⟪u,(reprOp g).adjoint (reprOp g u)⟫.re
  rw [adjoint_inner_right]
  exact inner_self_nonneg (𝕜:=ℂ) (x:=reprOp g u)

def law := RealRMK.rieszMeasure (state a u)

instance finite_law : IsFiniteMeasure (law a u):=by
  let one:=CompactlySupportedContinuousMap.ContinuousMap.liftCompactlySupported (1:C(↥(spectrum ℝ A),ℝ))
  have b:=RealRMK.rieszMeasure_le_of_eq_one (state a u) (f:=one) (fun _=>zero_le_one)
    isCompact_univ (fun _ _=>rfl)
  exact ⟨lt_of_le_of_lt b ENNReal.ofReal_lt_top⟩

theorem int_law {f:ℝ→ℝ} (hf:ContinuousOn f (spectrum ℝ A)):
    (∫ t,f t.val ∂law a u)=⟪u,cfc f A u⟫.re:=by
  rw [cfc_apply f A a hf]
  let b:C(↥(spectrum ℝ A),ℝ):=⟨_,continuousOn_iff_continuous_restrict.mp hf⟩
  exact RealRMK.integral_rieszMeasure (state a u)
    (CompactlySupportedContinuousMap.ContinuousMap.liftCompactlySupported b)

end UV.PauliFierz.Spectral

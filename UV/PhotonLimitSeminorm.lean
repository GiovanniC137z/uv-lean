import UV.PhotonLimitStable
import UV.PhotonLimitTube

/-! One continuous Schwartz gauge suffices to bound each finite system of spatial readings. The gauge has no volume dependence. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Tempered
variable {E:Type} [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E]

theorem control_nn (μ:Measure E) (f:SchwartzMap E ℝ):0≤control μ f:=
  mul_nonneg (by positivity) (apply_nonneg _ _)

theorem control_zero (μ:Measure E):control μ 0=0:=by simp [control]

theorem control_ct (μ:Measure E):Continuous (control μ):=by
  let s:=Finset.Iic (μ.integrablePower,0)
  have h:=schwartz_withSeminorms ℝ E ℝ
  have c:Continuous ⇑(s.sup (schwartzSeminormFamily ℝ E ℝ)):=
    Seminorm.continuous_of_le
      (by
        change Continuous (fun x=>Seminorm.coeFnAddMonoidHom _ _ (∑ i ∈ s,schwartzSeminormFamily ℝ E ℝ i) x)
        simp_rw [map_sum,Finset.sum_apply]
        exact continuous_finset_sum _ fun i _=>h.continuous_seminorm i)
      (Seminorm.finset_sup_le_sum (schwartzSeminormFamily ℝ E ℝ) s)
  exact continuous_const.mul c

variable {I F:Type} [Fintype I] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
def gauge (μ:Measure E) (J:I→(F→L[ℝ] SchwartzMap E ℝ)):Testing.Gauge F where
  w f:=∑ i,control μ (J i f)
  nn _:=Finset.sum_nonneg (fun _ _=>control_nn _ _)
  zero:=by simp [control_zero]
  ct:=(continuous_finset_sum _ fun i _=>(control_ct μ).comp (J i).continuous).continuousAt

def budget (μ:Measure E) (M:I→ℝ):=∑ i,(∫ x,‖tail μ x‖ ∂μ)*M i

end Tempered
end UV.PhotonLimit

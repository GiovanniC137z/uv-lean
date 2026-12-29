import UV.OpticalEndpointLightHeatForm
import UV.OpticalEndpointLightPosition

/-! Positivity preservation of the free transfer (acting on real parts) implies the modulus comparison. Countably many scalar rotations suffice even for complex L² representatives. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
open Resolution Transfer
variable {J:V→L[ℂ]State P} (F:Frame J)

def Preserves:Prop:=∀ t:ℝ,0<t→∀ f:State P,(∀ᵐ w ∂P,0≤(f w).re)→
  ∀ᵐ w ∂P,0≤(flow F.b f F.E t w).re

theorem linear_heat (t:ℝ) (u v:State P) (c d:ℂ):
    flow F.b (c • u-d • v) F.E t=c • flow F.b u F.E t-d • flow F.b v F.E t:=by
  apply F.b.repr.injective
  refine lp.ext <| funext fun i=>?_
  rw [F.b.repr_apply_apply,F.b.repr_apply_apply,flow_at,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_right,inner_smul_right,inner_smul_right,flow_at,flow_at]
  ring

variable {F} (p:Preserves F)
include p
theorem rotation (z:State P) {t:ℝ} (m:0<t) (c:ℂ):
    ∀ᵐ w ∂P,(c*flow F.b z F.E t w).re≤‖c‖*(flow F.b (positive z) F.E t w).re:=by
  have a (f g:State P):∀ᵐ w ∂P,((((‖c‖:ℂ) • f-c • g) w)).re=
      ‖c‖*(f w).re-(c*g w).re:=by
    filter_upwards [Lp.coeFn_sub ((‖c‖:ℂ) • f) (c • g),
      Lp.coeFn_smul (‖c‖:ℂ) f,Lp.coeFn_smul c g] with w b d e
    rw [b,Pi.sub_apply,d,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      Complex.sub_re,Complex.re_ofReal_mul]
  have h:=p t m ((‖c‖:ℂ) • positive z-c • z) (by
    filter_upwards [a (positive z) z,positive_at z] with w b d
    rw [b,d,Complex.ofReal_re,sub_nonneg,←norm_mul]
    exact Complex.re_le_norm _)
  rw [linear_heat] at h
  filter_upwards [h,a (flow F.b (positive z) F.E t) (flow F.b z F.E t)] with w b d
  rwa [d,sub_nonneg] at b

theorem modulus_comparison (z:State P) {t:ℝ} (m:0<t):
    ⟪z,flow F.b z F.E t⟫.re≤⟪positive z,flow F.b (positive z) F.E t⟫.re:=by
  apply inner_mono
  obtain ⟨s,k,d⟩:=TopologicalSpace.exists_countable_dense ℂ
  have a:∀ᵐ w ∂P,∀ c∈s,(c*flow F.b z F.E t w).re≤‖c‖*(flow F.b (positive z) F.E t w).re:=
    (ae_ball_iff k).mpr fun c _=>rotation p z m c
  filter_upwards [a,positive_at z] with w b h
  have u:∀ c:ℂ,(c*flow F.b z F.E t w).re≤‖c‖*(flow F.b (positive z) F.E t w).re:=
    fun c=>closure_minimal (t:={j:ℂ|(j*flow F.b z F.E t w).re≤
        ‖j‖*(flow F.b (positive z) F.E t w).re}) (fun j e=>b j e)
      (isClosed_le (by fun_prop) (by fun_prop)) (d c)
  rw [RCLike.inner_apply,RCLike.inner_apply,h,Complex.conj_ofReal,mul_comm,mul_comm _ (‖z w‖:ℂ),
    Complex.re_ofReal_mul]
  simpa using u (conj (z w))


end UV.RadialLight

import UV.MagneticConversionSize

/-! Bounded pointwise multipliers in equal-time normal coordinates. The coordinate chart can include arbitrary spin and photon multiplicities. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η

structure Mask (Λ:Type) [MeasurableSpace Λ] where
  val:Λ→ℝ
  m:Measurable val
  nn:∀ x,0≤val x
  cap:∀ x,val x≤1

namespace Mask
variable (u:Mask Λ)

def run (v:N) (x:Λ):=(u.val x:ℂ)*v x

theorem mem (v:N): MemLp (u.run v) 2 η:=by
  apply (Lp.memLp v).mono ((Complex.continuous_ofReal.measurable.comp u.m).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable v))
  filter_upwards with x
  rw [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u.nn x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (u.cap x)

def mul:N→ₗ[ℂ] N where
  toFun v:=(u.mem v).toLp _
  map_add' v w:=by
    apply Lp.ext
    filter_upwards [(u.mem (v+w)).coeFn_toLp,(u.mem v).coeFn_toLp,(u.mem w).coeFn_toLp,
      Lp.coeFn_add v w,Lp.coeFn_add ((u.mem v).toLp _) ((u.mem w).toLp _)] with x a b c d e
    rw [a,e,Pi.add_apply,b,c,run,d,Pi.add_apply,mul_add];rfl
  map_smul' z v:=by
    apply Lp.ext
    filter_upwards [(u.mem (z • v)).coeFn_toLp,(u.mem v).coeFn_toLp,Lp.coeFn_smul z v,
      Lp.coeFn_smul z ((u.mem v).toLp _)] with x a b c d
    rw [RingHom.id_apply,a,d,Pi.smul_apply,b,run,run,c,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring

def op:N→L[ℂ] N:=u.mul.mkContinuous 1 (fun v=>by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(u.mem v).coeFn_toLp] with x h
  rw [show u.mul v x=u.run v x from h,run,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u.nn _)]
  exact mul_le_mul_of_nonneg_right (u.cap x) (norm_nonneg _))

theorem ae (v:N):∀ᵐ x ∂η,u.op v x=(u.val x:ℂ)*v x:=(u.mem v).coeFn_toLp

theorem swap (v w:N):⟪v,u.op w⟫=⟪u.op v,w⟫:=by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.ae v,u.ae w] with x a b
  rw [a,b,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem norm (v:N):‖u.op v‖≤‖v‖:=by
  rw [←one_mul ‖v‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [u.ae v] with x h
  rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u.nn _)]
  exact mul_le_mul_of_nonneg_right (u.cap x) (norm_nonneg _)

end Mask
end UV.Conversion

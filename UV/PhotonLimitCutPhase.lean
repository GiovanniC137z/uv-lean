import UV.OpticalEndpointBundleGlued

/-! Unitary changes of the temporal gauge in the single-particle Hilbert space. No differentiability of the unit multiplier is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment UV.SectorPlane
open AllStrength Magnetic SlabKernel
open scoped ComplexInnerProductSpace
variable {X:Type} [MeasurableSpace X] {μ ν:Measure X}


structure Phase (X:Type) [MeasurableSpace X] where
  val:X→ℂ
  m:Measurable val
  unit:∀ x,‖val x‖=1

namespace Phase
variable (p:Phase X) (μ:Measure X)

def flip:Phase X where
  val x:=conj (p.val x)
  m:=Complex.continuous_conj.measurable.comp p.m
  unit _:=by rw [Complex.norm_conj,p.unit]

theorem mem (v:Lp ℂ 2 μ):MemLp (fun x=>p.val x*v x) 2 μ:=
  (Lp.memLp v).of_le (p.m.mul (Lp.stronglyMeasurable v).measurable).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [norm_mul,p.unit,one_mul])

def act:Lp ℂ 2 μ→L[ℂ]Lp ℂ 2 μ:=
  LinearMap.mkContinuous
    { toFun:=fun v=>(p.mem μ v).toLp _
      map_add':=by
        intro v w
        apply Lp.ext
        filter_upwards [(p.mem μ (v+w)).coeFn_toLp,(p.mem μ v).coeFn_toLp,
          (p.mem μ w).coeFn_toLp,Lp.coeFn_add v w,
          Lp.coeFn_add ((p.mem μ v).toLp _) ((p.mem μ w).toLp _)] with x a b c d e
        rw [a,e,Pi.add_apply,b,c,d,Pi.add_apply,mul_add]
      map_smul':=by
        intro c v
        apply Lp.ext
        filter_upwards [(p.mem μ (c • v)).coeFn_toLp,(p.mem μ v).coeFn_toLp,
          Lp.coeFn_smul c v,Lp.coeFn_smul c ((p.mem μ v).toLp _)] with x a b d e
        rw [a,RingHom.id_apply,e,Pi.smul_apply,b,d,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
        ring }
    1 (by
      intro v
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(p.mem μ v).coeFn_toLp] with x a
      change ‖((p.mem μ v).toLp _) x‖≤_
      rw [a,norm_mul,p.unit])

theorem exact_act (v:Lp ℂ 2 μ):∀ᵐ x ∂μ,p.act μ v x=p.val x*v x:=(p.mem μ v).coeFn_toLp

theorem cancel (x:X):p.val x*conj (p.val x)=1:=by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p.unit]
  simp

theorem retract (v:Lp ℂ 2 μ):p.act μ (p.flip.act μ v)=v:=by
  apply Lp.ext
  filter_upwards [p.exact_act μ (p.flip.act μ v),p.flip.exact_act μ v] with x a b
  rw [a,b,←mul_assoc,flip]
  simp only [p.cancel,one_mul]

end Phase
end UV.PhotonLimit

import UV.OpticalEndpointHopClosed

/-! The diagonal of the rank-one carrier integral operator on the line. Both end functions are extended by zero and the two carrier variables are identified only after transformation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
open Product

def offSlab (T:ℝ) (f:ℝ→ℂ) := (Ioc 0 T).indicator f

def kernel (T:ℝ) (c:ℂ) (f g:ℝ→ℂ) (y z:ℝ) :=
  c*offSlab T f y*offSlab T g z

def planeMatrix (K:ℝ→ℝ→ℂ) (ξ η:ℝ) :=
  (∫ y,conj (UV.openingFourierWave ξ y)*
    (∫ z,K y z*UV.openingFourierWave η z))/((2*π:ℝ):ℂ)

theorem wave_zero {T:ℝ} (h:0<T) (f:ℝ→ℂ) (ξ:ℝ) :
    (∫ y,offSlab T f y*UV.openingFourierWave ξ y)=intervalAmplitude 0 T f ξ := by
  rw [intervalAmplitude,intervalIntegral.integral_of_le h.le,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with y
  by_cases b:y∈Ioc 0 T <;> simp [offSlab,b]

theorem plane_kernel {T:ℝ} (h:0<T) (c:ℂ) (f g:ℝ→ℂ) (ξ η:ℝ) :
    planeMatrix (kernel T c f g) ξ η=
      c*(intervalAmplitude 0 T f (-ξ)*intervalAmplitude 0 T g η)/((2*π:ℝ):ℂ) := by
  have e (y:ℝ) :
      (∫ z,kernel T c f g y z*UV.openingFourierWave η z)=
        c*offSlab T f y*intervalAmplitude 0 T g η := by
    simp_rw [kernel,mul_assoc (c*_),integral_const_mul,wave_zero h]
  rw [planeMatrix]
  simp_rw [e,UV.opening_fourier_wave_conj]
  congr 1
  rw [←wave_zero h f,←integral_mul_const,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem carrier_trace {T:ℝ} (h:0<T) (c:ℂ) {f g:ℝ→ℂ} (u:proper f) (v:proper g) :
    (∀ ξ,planeMatrix (kernel T c f g) ξ ξ=c*port T f g ξ) ∧
    Integrable (fun ξ=>planeMatrix (kernel T c f g) ξ ξ) ∧
    (∫ ξ,planeMatrix (kernel T c f g) ξ ξ)=∫ y,kernel T c f g y y := by
  have a (ξ:ℝ) : planeMatrix (kernel T c f g) ξ ξ=c*port T f g ξ := by
    rw [plane_kernel h,port,mul_div_assoc]
  obtain ⟨i,e⟩:=port_sewn h u v
  refine ⟨a,?_⟩
  simp_rw [a]
  refine ⟨i.const_mul c,?_⟩
  rw [integral_const_mul,e,←integral_const_mul]
  have q (y:ℝ) : kernel T c f g y y =
      (Ioc 0 T).indicator (fun r=>c*(f r*g r)) y := by
    by_cases b:y∈Ioc 0 T <;>simp [kernel,offSlab,b,mul_assoc]
  simp_rw [q,integral_indicator measurableSet_Ioc]

end Hopping

end UV.OpticalMoment

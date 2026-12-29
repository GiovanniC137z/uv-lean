import UV.PhotonLimitTrigPositive
import UV.PhotonLimitSecond

/-! Countably many small Weyl probes recover each real coordinate. This gives a measurable inverse on the image and does not require a boundedness assumption on magnetic measurements. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable {D:Law}
open Submodule

open UV.OpticalMoment Magnetic
namespace State
variable (X Y:State D F)


open Spectral SlabPhoton.Vacuum
variable {J:Type}
abbrev Series (J:Type):=J×ℕ→ℂ

def sampleSeries (f:J→F) (u:Space F):Series J:=
  fun j=>coordinate (gap j.2 • f j.1) u
omit [TopologicalSpace F] in
theorem series_ct (f:J→F):Continuous (sampleSeries f):=
  continuous_pi fun _=>(coordinate _).continuous
def decode (u:Series J) (j:J):=limUnder atTop (fun n=>(u (j,n)).im/gap n)
theorem decode_m:Measurable (decode (J:=J)):=by
  apply measurable_pi_lambda
  intro j
  exact (StronglyMeasurable.limUnder (f:=fun n (u:Series J)=>(u (j,n)).im/gap n)
    (l:=atTop) (fun _=>Measurable.stronglyMeasurable (by fun_prop))).measurable

theorem recover (x:ℝ):Tendsto (fun n=>(character (gap n*x)).im/gap n) atTop (𝓝 x):=by
  have a:=gaps.mul_const x
  rw [zero_mul] at a
  have h:=((continuous_sinc.tendsto _).comp a).mul_const x
  rw [sinc_zero,one_mul] at h
  refine h.congr fun n=>?_
  rw [character,Complex.exp_ofReal_mul_I_im]
  change sinc (gap n*x)*x=_
  by_cases b:x=0
  · simp [b]
  have :=gap_pos n
  rw [sinc_of_ne_zero (mul_ne_zero this.ne' b)]
  field_simp

def record (f:J→F) (ω:D.Ω):=sampleSeries f (encode (X.z ω))
theorem record_m (f:J→F):Measurable (X.record f):=
  measurable_pi_lambda _ fun _=>X.coord_m _
theorem decode_record (f:J→F) (ω:D.Ω):decode (X.record f ω)=fun j=>X.z ω (f j):=by
  funext j
  apply Tendsto.limUnder_eq
  refine (recover (X.z ω (f j))).congr fun n=>?_
  rw [record,sampleSeries,phase_at,map_smul (X.z ω),smul_eq_mul]

end State

end Testing
end UV.PhotonLimit

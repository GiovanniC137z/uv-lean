import UV.OpticalEndpointFormInteraction

/-! The bound at fixed depth has a freely selectable coefficient in front of the particle number. In particular one half of the mass term suffices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [LinearOrder K] [DecidableEq Γ]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ))
variable {p h:I→K} (ip:Function.Injective p) (ih:Function.Injective h)

namespace Link
variable (L:Link Ω I) [IsFiniteMeasure μ]
include ip ih

theorem interaction_fibre {cap:ℝ} (L:Link Ω I cap) : Fibre (L.interaction P p h):=by
  refine ⟨L.interaction_pair P ip ih,L.interaction_m P ip ih,?_⟩
  intro x y F a b
  have u:ContinuousOn (fun r:ℝ=>r^(-L.s)) interval:=
    continuousOn_id.rpow_const fun r hr=>Or.inl hr.1.ne'
  obtain ⟨D,l⟩:=a.exists_bound_of_continuousOn (u.mono b)
  refine ⟨1/4*(number x+number y)+(1/1*L.C)*D*(‖embed _ x‖^2+‖embed _ y‖^2),fun r hr=>?_⟩
  apply (L.interaction_bound P ip ih x y zero_lt_one (b hr)).trans
  have u':r^(-L.s)≤D:=(le_abs_self _).trans (l _ hr)
  have e:=L.nn
  gcongr

omit [IsFiniteMeasure μ] in
theorem interaction_small {m:ℝ} (hm:0<m) {n:Form (Test K Γ)}
    (k:∀ r∈interval,∀ x,m*number x≤(n r x x).re):
    Chart.LocalSmall (embed _) n (L.interaction P p h) L.s (2*(1/m*L.C)):=by
  have a:=L.nn
  refine ⟨L.pos,L.sub,by positivity,fun r hr x=>?_⟩
  apply (Complex.abs_re_le_norm _).trans
  apply (L.interaction_bound P ip ih x x hm hr).trans
  linarith only [k r hr x]
end Link

end Band

end UV.WilsonForm

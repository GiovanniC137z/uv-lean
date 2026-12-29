import UV.PhotonLimitTestLimit
import UV.PhotonLimitExtend

/-! Uniform integrability of a single random bound ensures tightness on weakly compact sets of continuous linear functionals. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F]
namespace State
variable {D:Law} {R:State D F} {p:Gauge F} {B:ℝ}


def Controlled (R:State D F) (p:Gauge F) (B:ℝ):Prop:=
  ∃ s:D.Ω→ℝ, Integrable s D.μ ∧ (∀ ω,0≤s ω) ∧ (∫ ω,s ω ∂D.μ)≤B ∧
    ∀ ω f,|R.z ω f|≤s ω*p.w f

def observe (R:State D F) (g:Observation F):=∫ ω,g (R.z ω) ∂D.μ

variable (h:R.Controlled p B)
include h
theorem observes (g:Observation F):Measurable (fun ω=>g (R.z ω)):=by
  obtain ⟨s,_,_,_,a⟩:=h
  choose u _ t using fun n:ℕ=>p.extension (n:ℝ) g
  apply measurable_of_tendsto_metrizable (fun n=>R.real_m (u n))
  apply tendsto_pi_nhds.mpr
  intro ω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (s ω))] with n e
  exact (t n (R.z ω) fun f=>(a ω f).trans (mul_le_mul_of_nonneg_right e (p.nn f))).symm

theorem observation_int (g:Observation F):Integrable (fun ω=>g (R.z ω)) D.μ:=
  Integrable.of_bound (observes h g).aestronglyMeasurable ‖g‖
    (ae_of_all _ fun _=>g.norm_coe_le_norm _)

theorem observation_error (g:Observation F) (M:ℝ) (m:0<M) (a:C(Space F,ℝ))
    (w:∀ y,|a y|≤‖g‖) (e:∀ x:WeakDual ℝ F,(∀ f,|x f|≤M*p.w f)→a (encode x)=g x):
    dist (R.observe g) (R.avgReal a)≤2*‖g‖/M*B:=by
  have i:Integrable (fun ω=>a (encode (R.z ω))) D.μ:=
    Integrable.of_bound (R.real_m a).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun _=>by rw [Real.norm_eq_abs];exact w _)
  rw [observe,avgReal,dist_eq_norm,←integral_sub (observation_int h g) i]
  have j:=observation_int h g
  obtain ⟨s,d,z,b,l⟩:=h
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (j.sub i).norm
    (d.const_mul (2*‖g‖/M)) ?_).trans ?_
  · intro ω
    change ‖g (R.z ω)-a (encode (R.z ω))‖≤(2*‖g‖/M)*s ω
    rcases le_total (s ω) M with u|u
    · rw [e _ (fun f=>(l ω f).trans (mul_le_mul_of_nonneg_right u (p.nn _))),sub_self,norm_zero]
      exact mul_nonneg (by positivity) (z ω)
    refine (norm_sub_le ..).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ m]
    have r:=g.norm_coe_le_norm (R.z ω)
    have q:‖a (encode (R.z ω))‖≤‖g‖:=by rw [Real.norm_eq_abs];exact w _
    nlinarith [mul_le_mul_of_nonneg_left u (norm_nonneg g)]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left b (by positivity)
end State

end Testing
end UV.PhotonLimit

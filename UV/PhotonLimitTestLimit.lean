import UV.PhotonLimitTestState

/-! Characteristic convergence passes to all continuous character-space observables by uniform approximation. -/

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


namespace State
def realTest (a:C(Space F,ℝ)):C(Space F,ℂ):=⟨fun x=>a x,Complex.continuous_ofReal.comp a.continuous⟩
def avgReal (R:State D F) (a:C(Space F,ℝ)):=∫ ω,a (encode (R.z ω)) ∂D.μ
theorem real_m (R:State D F) (a:C(Space F,ℝ)):Measurable (fun ω=>a (encode (R.z ω))):=by
  simpa only [atSample,realTest,ContinuousMap.coe_mk,Complex.ofReal_re,Function.comp_def] using
    Complex.continuous_re.measurable.comp (R.test_m (realTest a))
theorem coe_avg (R:State D F) (a:C(Space F,ℝ)):R.avg (realTest a)=(R.avgReal a:ℂ):=
  integral_complex_ofReal (f:=fun ω=>a (encode (R.z ω)))

variable {B:ℕ→Law} {R:∀ n,State (B n) F} {P:State D F}

def Approaches (R:∀ n,State (B n) F) (P:State D F):Prop:=
  ∀ f,Tendsto (fun n=>(R n).char f) atTop (𝓝 (P.char f))

variable (h:Approaches R P)
include h
theorem finite_limit {a:C(Space F,ℂ)} (e:a∈span ℂ (range coordinate)):
    Tendsto (fun n=>(R n).avg a) atTop (𝓝 (P.avg a)):=by
  induction e using span_induction with
  | mem a m =>
    obtain ⟨i,rfl⟩:=m
    exact h i
  | zero => simp [avg,atSample]
  | add a b _ _ ta tb =>
    have k {Y:Law} (S:State Y F):S.avg (a+b)=S.avg a+S.avg b:=
      integral_add (S.test_int a) (S.test_int b)
    simp only [k]
    exact ta.add tb
  | smul z a _ t =>
    have k {Y:Law} (S:State Y F):S.avg (z • a)=z*S.avg a:=integral_const_mul z (S.atSample a)
    simp only [k]
    exact t.const_mul z

theorem test_limit (a:C(Space F,ℂ)):
    Tendsto (fun n=>(R n).avg a) atTop (𝓝 (P.avg a)):=by
  obtain ⟨v,b,t⟩:=near a
  apply approximate
  intro ε p
  obtain ⟨i,e⟩:=(t.eventually (Metric.ball_mem_nhds a p)).exists
  have w:dist a (v i)≤ε:=by rw [dist_comm];exact le_of_lt e
  exact ⟨_,_,finite_limit h (b i),fun n=>((R n).avg_dist ..).trans w,(P.avg_dist ..).trans w⟩

theorem real_limit (a:C(Space F,ℝ)):
    Tendsto (fun n=>(R n).avgReal a) atTop (𝓝 (P.avgReal a)):=by
  have s:=test_limit h (realTest a)
  simp only [coe_avg] at s
  exact (Complex.continuous_re.tendsto _).comp s
end State

end Testing
end UV.PhotonLimit

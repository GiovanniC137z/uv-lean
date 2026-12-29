import UV.PhotonLimitCommonSet
import UV.PhotonLimitReadings

/-! Finite systems of tested generalized fields are genuine random continuous linear functionals. Any family of null tests vanishes simultaneously on almost every path. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Law
variable (D:Law)


variable {I:Type}
theorem sum_paths (s:Finset I) (v:I→D.H) (z:I→D.Ω→ℝ) (h:∀ i,z i=ᵐ[D.μ] ⇑(v i)):
    (fun ω=>∑ i ∈ s,z i ω)=ᵐ[D.μ] ⇑(∑ i ∈ s,v i):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ..).symm
  | @insert i s a ih =>
    simp only [Finset.sum_insert a]
    filter_upwards [h i,ih,Lp.coeFn_add (v i) (∑ j ∈ s,v j)] with ω e p r
    rw [r,e,p]
    rfl

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [LocallyCompactSpace E] (μ:Measure E) [SFinite μ] [μ.HasTemperateGrowth]
    {A F:Type} [Nonempty A] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [Fintype I]

def Realized (T:F→D.H) (g:A→F):Prop:=
  ∃ z:D.Ω→(F→L[ℝ] ℝ),(∀ f,Measurable (fun ω=>z ω f) ∧ (fun ω=>z ω f)=ᵐ[D.μ] ⇑(T f)) ∧
    ∀ᵐ ω ∂D.μ,∀ a,z ω (g a)=0

open Tempered Testing

theorem vector_control (J:I→(F→L[ℝ] SchwartzMap E ℝ)) (X:I→E→D.H)
    (c:∀ i,Continuous (X i)) (M:I→ℝ) (b:∀ i x,‖X i x‖≤M i)
    (T:F→D.H) (h:∀ f,T f=∑ i,∫ x,(J i f) x • X i x ∂μ)
    (g:A→F) (t:∀ a,T (g a)=0):
    ∃ R:Testing.State D F,R.Reads T ∧ R.Controlled (gauge μ J) (budget μ M) ∧
      ∀ᵐ ω ∂D.μ,∀ a,R.z ω (g a)=0:=by
  choose z r cost s using fun i=>D.tempered μ (X i) (c i) ⟨M i,b i⟩
  let Y (ω:D.Ω):F→L[ℝ] ℝ:=∑ i,(z i ω).comp (J i)
  have a (f:F):Measurable (fun ω=>Y ω f) ∧ (fun ω=>Y ω f)=ᵐ[D.μ] ⇑(T f):=by
    simp only [Y,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,h]
    exact ⟨Finset.measurable_fun_sum _ fun i _=>(s i _).1,
      D.sum_paths _ _ _ fun i=>(s i _).2⟩
  let R:Testing.State D F:=⟨Y,fun f=>(a f).1⟩
  refine ⟨R,fun f=>(a f).2,?_,?_⟩
  · choose u i bnd e l using fun i=>cost i (M i) (b i)
    refine ⟨fun ω=>∑ k,u k ω,integrable_finset_sum _ fun k _=>i k,
      fun ω=>Finset.sum_nonneg (fun k _=>bnd k ω),?_,?_⟩
    · rw [integral_finset_sum _ fun k _=>i k]
      exact Finset.sum_le_sum (fun k _=>e k)
    intro ω f
    change |Y ω f|≤(∑ k,u k ω)*(∑ k,control μ (J k f))
    simp only [Y,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _=>?_ )
    exact (l k ω _).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f:=fun j=>control μ (J j f)) (fun j _=>control_nn ..)
        (Finset.mem_univ k)) (bnd k ω))
  change ∀ᵐ ω ∂D.μ,∀ j,Y ω (g j)=0
  simp only [Y,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
  apply simultaneously μ D z r (fun j i=>J i (g j))
  intro j
  have e:=(a (g j)).2
  rw [t] at e
  simpa only [Y,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply] using
    (e.trans (Lp.coeFn_zero ..))

theorem vector (J:I→(F→L[ℝ] SchwartzMap E ℝ)) (X:I→E→D.H)
    (c:∀ i,Continuous (X i)) (b:∀ i,∃ M,∀ x,‖X i x‖≤M)
    (T:F→D.H) (h:∀ f,T f=∑ i,∫ x,(J i f) x • X i x ∂μ)
    (g:A→F) (t:∀ a,T (g a)=0):D.Realized T g:=by
  choose M m using b
  obtain ⟨R,a,_,u⟩:=D.vector_control μ J X c M m T h g t
  exact ⟨R.z,fun f=>⟨R.measurable f,a f⟩,u⟩

end Law
end UV.PhotonLimit

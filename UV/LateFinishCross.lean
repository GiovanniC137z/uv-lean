import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Mixed response of a genuinely joint law. The finite Taylor computation
uses the unnormalized raw moments, and retains every term that can affect
the derivatives in e (twice), u (once) and v (once). -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Filter Real
open scoped Topology

def logSecond (L M : ℝ) := deriv (deriv (fun e : ℝ => log (1+L*e+M*e^2/2))) 0

theorem log_second (L M : ℝ) : logSecond L M = M-L^2 := by
  let p := fun e : ℝ => 1+L*e+M*e^2/2
  have hp (e) : HasDerivAt p (L+M*e) e := by
    unfold p
    convert (((hasDerivAt_id' e).const_mul L).const_add 1).add
      ((((hasDerivAt_id' e).pow 2).const_mul M).div_const 2) using 1
    ring
  have ne : p 0 ≠ 0 := by simp [p]
  have eqn : deriv (fun e => log (p e)) =ᶠ[𝓝 0] (fun e => L+M*e)/p := by
    filter_upwards [(hp 0).continuousAt.eventually_ne ne] with e he
    exact ((hp e).log he).deriv
  unfold logSecond
  rw [eqn.deriv_eq,((((hasDerivAt_id' (0:ℝ)).const_mul M).const_add L).div (hp 0) ne).deriv]
  simp [p]
  ring

/-- Two probe coordinates. R(v) is the part independent of u and D(v)
is its pure quadratic coefficient. They need not be independent of v. -/
def mixedOpening (B A W T C H : ℝ) (R D : ℝ → ℝ) :=
  deriv (fun v => deriv (fun u =>
    logSecond (B+A*v+u*(W+v*T)) (R v+2*u*(C+v*H)+u^2*D v)) 0) 0 / 2

private theorem opening (B A T C H : ℝ) (R D : ℝ → ℝ) :
    mixedOpening B A 0 T C H R D = H-B*T := by
  have e (v : ℝ) : deriv (fun u =>
      logSecond (B+A*v+u*(0+v*T)) (R v+2*u*(C+v*H)+u^2*D v)) 0 =
      2*(C+v*H) - 2*(B+A*v)*(v*T) := by
    simp_rw [log_second]
    have a := hasDerivAt_id' (0:ℝ)
    have d := ((((a.const_mul 2).mul_const (C+v*H)).const_add (R v)).add
      ((a.pow 2).mul_const (D v))).sub (((a.mul_const (0+v*T)).const_add (B+A*v)).pow 2)
    exact d.deriv.trans (by ring)
  unfold mixedOpening
  simp_rw [e]
  have a := hasDerivAt_id' (0:ℝ)
  have d := (((a.mul_const H).const_add C).const_mul 2).sub
    ((((a.const_mul A).const_add B).const_mul 2).mul (a.mul_const T))
  exact congrArg (fun x => x/2) d.deriv |>.trans (by ring)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The two b derivatives and the mixed b,J derivative, expressed on
the actual reference law. R and D from the mixed derivative above
are respectively the unmarked and twice-marked moments in the i slot.
Differentiating the normalized J tilt inserts Yⱼ−E Yⱼ. -/
theorem joint_cross (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y ℓ : ι → Ω → ℝ) (M : ι → ι → Ω → ℝ)
    (m : ∀ j,(∫ x,Y j x ∂μ)=0) (l : ∀ i,(∫ x,ℓ i x ∂μ)=0)
    (symm : ∀ i j,M i j=M j i)
    (iB : ∀ i j,Integrable (fun x => ℓ i x*Y j x) μ)
    (iM : ∀ i j,Integrable (fun x => (∑ k,M i k x*Y k x)*Y j x) μ) :
    let L := fun x => ∑ i,ℓ i x*Y i x
    let J := fun i x => ∑ k,M i k x*Y k x
    let Q := fun x => ∑ i,J i x*Y i x
    let B := ∫ x,L x ∂μ
    let T := fun i j => ∫ x,ℓ i x*Y j x ∂μ
    let N := fun i j => ∫ x,M i j x ∂μ
    let d := fun j x => Y j x - ∫ y,Y j y ∂μ
    let V := logSecond B (∫ x,Q x ∂μ)
    let K := fun i j => mixedOpening B (∫ x,ℓ j x ∂μ) (∫ x,ℓ i x ∂μ) 0 (∫ x,J i x ∂μ)
      ((N i j+N j i)/2) (fun v => (∫ x,Q x ∂μ)+2*v*(∫ x,J j x ∂μ)+v^2*N j j)
      (fun _ => N i i)
    let H := fun i j => mixedOpening B (∫ x,L x*d j x ∂μ) (∫ x,ℓ i x ∂μ)
      (∫ x,ℓ i x*d j x ∂μ) (∫ x,J i x ∂μ) (∫ x,J i x*d j x ∂μ)
      (fun v => (∫ x,Q x ∂μ)+v*(∫ x,Q x*d j x ∂μ))
      (fun v => N i i+v*(∫ x,M i i x*d j x ∂μ))
    (∀ i j,K i j=N i j) ∧ V = (∫ x,Q x ∂μ)-B^2 ∧
      (∀ i j,H i j=(∫ x,J i x*Y j x ∂μ)-B*T i j) ∧ (∑ i,H i i) = V := by
  intro L J Q B T N d V K H
  have eh (i j) : H i j=(∫ x,J i x*Y j x ∂μ)-B*T i j := by
    simp only [H,d,m,l,sub_zero,opening,T]
  refine ⟨?_,log_second _ _,eh,?_⟩
  · intro i j
    have e : N j i = N i j := by unfold N; rw [symm j i]
    simp only [K,l,opening,e]
    ring
  · simp only [eh,Finset.sum_sub_distrib,←Finset.mul_sum]
    have a : (∫ x,Q x ∂μ) = ∑ i, ∫ x,J i x*Y i x ∂μ :=
      integral_finset_sum _ fun i _ => iM i i
    have b : B = ∑ i, T i i := integral_finset_sum _ fun i _ => iB i i
    unfold V
    rw [←a,←b,log_second,sq]

end UV.LateFinish

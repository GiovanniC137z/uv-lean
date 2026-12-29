import UV.OpticalEndpointFormSlot

/-! Extending orthogonality from Hermite products to arbitrary finite tensors by single-coordinate continuous linearity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.RootMagnetic UV.SlabPhoton ProbabilityTheory
namespace Band
namespace Oscillator
variable {I:Type} [DecidableEq I]

variable {u:Field I}
omit [DecidableEq I] in
theorem vanishes (H:One→L[ℂ] Field I) (a:∀ n,⟪H (mode n),u⟫=0) (v:One):
    ⟪H v,u⟫=0:=by
  have h:=((mode.hasSum_repr v).mapL H).tendsto_sum_nat
  have k:=h.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=u))
  have e (s:Finset ℕ):⟪∑ i∈s,H (mode.repr v i • mode i),u⟫=0:=by
    simp only [sum_inner,map_smul,inner_smul_left,a,mul_zero,Finset.sum_const_zero]
  exact tendsto_nhds_unique k (tendsto_const_nhds.congr (fun _=> (e _).symm))

theorem tensor_zero (h:∀ k,⟪vector k,u⟫=0) (s E:Finset I) (a:I→One)
    (q:∀ i∈s,i∉E→∃ n,a i=mode n):
    ⟪tensor s a,u⟫=0:=by
  classical
  induction E using Finset.induction_on generalizing a with
  | empty=>
    have b:∀ i,∃ n,i∈s→a i=mode n:=by
      intro i
      by_cases d:i∈s
      · obtain ⟨n,l⟩:=q i d (Finset.notMem_empty _)
        exact ⟨n,fun _=>l⟩
      exact ⟨0,fun k=>False.elim (d k)⟩
    choose k hk using b
    obtain ⟨l,e⟩:=box_modes s k
    have t:tensor s a=tensor s (fun i=>mode (k i)):=by
      apply Lp.ext
      filter_upwards [tensor_ae s a,tensor_ae s (fun i=>mode (k i))] with x g z
      rw [g,z];exact Finset.prod_congr rfl fun i hi=>by rw [hk i hi]
    rw [t,e,h]
  | @insert i E _ ih=>
    by_cases d:i∈s
    · have w (n:ℕ):⟪changeSlot d a (mode n),u⟫=0:=by
        apply ih (Function.update a i (mode n))
        intro j hj p
        by_cases c:j=i
        · subst j;exact ⟨n,Function.update_self ..⟩
        rw [Function.update_of_ne c]
        exact q j hj (by simp [c,p])
      have z:=vanishes _ w (a i)
      change ⟪tensor s (Function.update a i (a i)),u⟫=0 at z
      rwa [Function.update_eq_self] at z
    apply ih a
    intro j hj p
    exact q j hj (by simp [show j≠i by rintro rfl;contradiction,p])

end Oscillator
end Band

end UV.WilsonForm

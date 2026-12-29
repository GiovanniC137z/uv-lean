import UV.OpticalEndpointLightFrame

/-! Closed range of a form graph gives the Hilbert realization, with the literal form domain mapped onto its entirety. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution
open UV.WilsonForm UV.WilsonForm.Lowest ContinuousLinearMap
variable {D Z:Type} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {ι:D→ₗ[ℂ]Z} {q:D→D→ℂ}

structure Realized (ι:D→ₗ[ℂ]Z) (q:D→D→ℂ) where
  form:Closed ι q
  onto:Function.Surjective form.z
  h:Compact form.j
  total:DenseRange form.j

variable {T:Type} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [CompleteSpace T]
theorem realize (u:D→ₗ[ℂ]T)
    (a:Function.Injective ι) (d:DenseRange ι)
    (m:∀ x y,q x y=⟪u x,u y⟫) (b:∀ x,‖ι x‖≤‖u x‖)
    (c:IsClosed (LinearMap.range u:Set T))
    (t:∀ x:ℕ→D,∀ C:ℝ,(∀ i,‖u (x i)‖≤C)→∃ v:ℕ→ℕ,StrictMono v ∧ CauchySeq (fun i=>ι (x (v i)))):
    Nonempty (Realized ι q):=by
  have iu:Function.Injective u:=by
    apply (injective_iff_map_eq_zero u).mpr
    intro x h
    have w:=b x
    rw [h,norm_zero] at w
    exact a ((norm_le_zero_iff.mp w).trans (map_zero ι).symm)
  let L:=LinearMap.range u
  letI :CompleteSpace L:=c.completeSpace_coe
  let e:D≃ₗ[ℂ]L:=LinearEquiv.ofInjective u iu
  have w (x:D):‖e x‖=‖u x‖:=rfl
  have r (y:L):‖ι (e.symm y)‖≤‖y‖:=by
    obtain ⟨x,rfl⟩:=e.surjective y
    rw [e.symm_apply_apply,w]
    exact b _
  let j:L→L[ℂ]Z:=(ι.comp e.symm.toLinearMap).mkContinuous 1
    (fun x=>by rw [one_mul];exact r _)
  have h (x:D):j (e x)=ι x:=congrArg ι (e.symm_apply_apply x)
  have l:Compact j:=by
    refine ⟨a.comp e.symm.injective,r,?_⟩
    intro x C g
    refine t (fun i=>e.symm (x i)) C fun i=>?_
    rw [←w,e.apply_symm_apply]
    exact g _
  have k:DenseRange j:=fun z=>closure_mono (show range ι⊆range j by
    rintro _ ⟨x,rfl⟩;exact ⟨_,h x⟩) (d z)
  exact ⟨⟨⟨L,e.toLinearMap,j,e.surjective.denseRange,h,fun x y=>(m x y).symm⟩,e.surjective,l,k⟩⟩

end Resolution

end UV.RadialLight

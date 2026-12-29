import UV.OpticalEndpointLightProjection
import UV.OpticalEndpointLightSpectrum

/-! The normalized product-state evolution tends in norm to a ground vector on the literal domain. No limits of traces or eigenvector enumeration are required. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution
open UV.WilsonForm UV.WilsonForm.Lowest ContinuousLinearMap
variable {D Z:Type} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {ι:D→ₗ[ℂ]Z} {q:D→D→ℂ}
variable [CompleteSpace Z] (c:Realized ι q)

namespace Realized
open Transfer
variable {μ:ℝ}
def prepared (u:Z):Z:=((‖u‖⁻¹:ℝ):ℂ) • u
omit [CompleteSpace Z] in
theorem prepared_unit {u:Z} (a:u≠0):‖prepared u‖=1:=by
  rw [prepared,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_pos_iff.mpr a).ne']
omit [CompleteSpace Z] in
theorem prepared_c {u:Z} (a:u≠0):ContinuousAt (prepared (Z:=Z)) u:=by
  have t:=continuous_norm.continuousAt.inv₀ (norm_pos_iff.mpr a).ne'
  exact (Complex.continuous_ofReal.continuousAt.comp t).smul continuousAt_id

theorem select (m:1≤μ) (f:∀ y,μ*‖ι y‖^2≤(q y y).re) {z:D}
    (a:tested (ι:=ι) (q:=q) μ z) (v:Z) (p:⟪ι z,v⟫≠0):
    ∃ y:D,‖ι y‖=1 ∧ tested (ι:=ι) (q:=q) μ y ∧
      Tendsto (fun t=>prepared (flow c.eigen.b v (c.eigen.delta μ) t)) atTop (𝓝 (ι y)):=by
  have l:Floor c.form.j μ:=by
    refine ⟨m,fun y=>?_⟩
    obtain ⟨x,rfl⟩:=c.onto y
    rw [c.form.test,c.form.square]
    exact f _
  let w:=c.eigen.proj μ v
  have n:w≠0:=by
    intro u
    have h:=c.eigen.fixed_pair μ ((c.actual μ z).mpr a) v
    rw [c.form.test,show c.eigen.proj μ v=0 from u,inner_zero_right] at h
    exact p h.symm
  obtain ⟨u,r,h⟩:=c.eigen.projected μ v
  obtain ⟨y,k⟩:=c.onto (((‖w‖⁻¹:ℝ):ℂ) • u)
  have e:ι y=prepared w:=by rw [←c.form.test,k,map_smul,r];rfl
  refine ⟨y,?_,(c.actual μ y).mp ?_,?_⟩
  · rw [e];exact prepared_unit n
  · rw [k]
    intro t
    rw [map_smul,inner_smul_right,inner_smul_right,h,mul_left_comm]
  rw [e]
  exact (prepared_c n).tendsto.comp (Transfer.limit _ _ _ (c.eigen.lower μ l))
end Realized

end Resolution

end UV.RadialLight

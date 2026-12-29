import UV.OpticalEndpointLightRealize

/-! All spectral vectors belong to the actual domain. The ground equation and every spectral test are written using the original form. -/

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
def tested (E:ℝ) (u:D):Prop:=∀ y:D,q y u=(E:ℂ)*⟪ι y,ι u⟫
def eigen:Frame c.form.j:=(decompose c.form.j c.h c.total).some
def lift (i:c.eigen.I):D:=(c.onto (c.eigen.w i)).choose
theorem member (i:c.eigen.I):c.form.z (c.lift i)=c.eigen.w i:=(c.onto _).choose_spec
theorem basis (i:c.eigen.I):ι (c.lift i)=c.eigen.b i:=by
  rw [←c.form.test,c.member,c.eigen.value]

omit [CompleteSpace Z] in
theorem actual (E:ℝ) (x:D):Level c.form.j E (c.form.z x) ↔ tested (ι:=ι) (q:=q) E x:=by
  constructor
  · intro h y
    simpa only [c.form.test,c.form.law] using h (c.form.z y)
  intro h v
  obtain ⟨u,rfl⟩:=c.onto v
  rw [c.form.law,c.form.test,c.form.test]
  exact h _

theorem test (i:c.eigen.I):tested (ι:=ι) (q:=q) (c.eigen.E i) (c.lift i):=by
  rw [←c.actual,c.member]
  exact c.eigen.level _

omit [CompleteSpace Z] in
include c in
theorem normalized [Nontrivial Z]:∃ μ:ℝ,1≤μ ∧ (∀ y,μ*‖ι y‖^2≤(q y y).re) ∧
    ∃ x,‖ι x‖=1 ∧ (q x x).re=μ:=by
  have n:Nontrivial c.form.Y:=by
    obtain ⟨z,w⟩:=exists_ne (0:Z)
    obtain ⟨v,hv⟩:=c.total.exists_dist_lt z (norm_pos_iff.mpr w)
    exact ⟨v,0,fun a=>by rw [a,map_zero,dist_zero_right] at hv;exact (lt_irrefl _) hv⟩
  obtain ⟨μ,b,v,h,t⟩:=attaining c.h
  obtain ⟨x,rfl⟩:=c.onto v
  rw [c.form.test] at h
  rw [c.form.square] at t
  refine ⟨μ,b.1,fun y=>?_,x,h,t⟩
  simpa only [c.form.test,c.form.square] using b.2 (c.form.z y)

include c in
theorem at_bottom {μ:ℝ} (m:1≤μ) (f:∀ y,μ*‖ι y‖^2≤(q y y).re) {x:D}
    (e:(q x x).re=μ*‖ι x‖^2):tested (ι:=ι) (q:=q) μ x:=by
  rw [←c.actual]
  refine equation ⟨m,?_⟩ ?_
  · intro y
    obtain ⟨u,rfl⟩:=c.onto y
    rw [c.form.test,c.form.square]
    exact f _
  rw [c.form.test,c.form.square,e]

end Realized

end Resolution

end UV.RadialLight

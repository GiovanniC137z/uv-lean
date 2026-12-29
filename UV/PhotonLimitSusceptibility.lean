import UV.PhotonLimitSlab

/-! The full normalized photon law has aperture-independent tails at every fixed free norm. The scalar potential and all oscillator tones participate in the comparison. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open scoped Classical
variable {R a m σ g C:ℝ} (hr:0<R) (ha:0<a) (hs:0<σ) (hg:2*|g|<m)
  (hR:1≤R) (L q:ℝ)


include hs hg hR
theorem slab_bounds (hC:0≤C) (hb:(∑' k,price m σ g R k)≤C) (e:52192*C*q^2<1)
    {u:Sample} (hu:Summable fun i=>u i^2):
    let A:=slab hr ha hs hg hR L q
    let x:=A.test (isonormal canonical u)
    A.law.mean x=0 ∧ Between (52192*C*q^2) (standard u) (‖x‖^2) ∧
      Controlled A.law x (risk (52192*C*q^2) (standard u)):=by
  intro A x
  have p:A.law.mean x=0:=center hr ha hs hg hR L q hu
  refine ⟨p,?_,?_⟩
  · have gg:=A.connected (isonormal canonical u)
    change ‖x‖^2-A.law.mean x^2=measured hr ha m σ g L q u at gg
    rw [p,zero_pow (by decide:2≠0),sub_zero] at gg
    rw [gg];exact exact_between hr ha hs hg hR hC hb L q u hu
  obtain ⟨r,s,t⟩:=weight_limit_ae hr ha hs hg hR L q
  have l:Tendsto (fun i=>SlabPhoton.cost (trunc (r i)) u) atTop (𝓝 (standard u)):=
    hu.hasSum.comp (trunc_limit.comp s)
  have c:Continuous (risk (52192*C*q^2)):=by unfold risk;fun_prop
  exact limit_four
    (fun i=>(projected_meas hr hs hg hR L q a (r i)).aestronglyMeasurable)
    (fun i=>ae_of_all _ (projected_dom hr hs hg hR L q a (r i))) t A rfl
    ((source_limit hu).comp s) ((c.tendsto _).comp l)
    (.of_forall fun i=>projected_four hr ha hs hg hR L q hb e u (r i)) p


end UV.PhotonLimit

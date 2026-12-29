import UV.PhotonLimitExponential
import UV.PhotonLimitLongSlab

/-! The full neutral slab, tested against an arbitrary finite-free-norm photon source, satisfies the uncentered Gaussian exponential estimate with the same curvature constant. -/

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

include hs hg hR in
theorem slab_mgf (hb:(∑' k,price m σ g R k)≤C) (e:52192*C*q^2<1)
    (u:Input) (t:ℝ):
    let P:=(slab hr ha hs hg hR L q).law
    let x:=neutral hr ha hs hg hR L q u
    Integrable (fun a=>exp (t*x a)) P.μ ∧
    (∫ a,exp (t*x a) ∂P.μ)≤exp (t^2*‖u‖^2/(1-52192*C*q^2)/2):=by
  intro P x
  have l:=slot_sum u
  obtain ⟨r,s,p⟩:=weight_limit_ae hr ha hs hg hR L q
  have b:Tendsto (fun i=>SlabPhoton.cost (trunc (r i)) u) atTop (𝓝 (‖u‖^2)):=
    l.comp (trunc_limit.comp s)
  have c:Continuous (priceTilt t (52192*C*q^2)):=by unfold priceTilt;fun_prop
  refine uncap (v:=x) (t:=t) (exp_pos _).le fun k=>?_
  exact cap_limit
    (fun i=>(projected_meas hr hs hg hR L q a (r i)).aestronglyMeasurable)
    (fun i=>ae_of_all _ (projected_dom hr hs hg hR L q a (r i))) p
    (slab hr ha hs hg hR L q) rfl
    ((source_limit l.summable).comp s) ((c.tendsto _).comp b)
    (capped_cont t k) (capped_le t k)
    (fun i=>projected_exp hr ha hs hg hR L q hb e _ (r i) t k)


end UV.PhotonLimit

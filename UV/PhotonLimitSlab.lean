import UV.PhotonLimitEven
import UV.PhotonLimitClamp

/-! The neutral slab at full resolution, including the scalar modes, has a centered joint law. This proof uses the real part of every closed word and one common cofinal approximation. -/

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


def slab (hs:0<σ) (hg:2*|g|<m) (hR:1≤R) (L q:ℝ):Weight (white Key) where
  f:=matter hr ha m σ g L q
  meas:=matter_meas hr ha hs hg hR L q
  pos _:=(exp_pos _).le
  bounded:=⟨_,dominated hr ha hs hg hR L q⟩
  int:=(integrable_const _).mono' (matter_meas hr ha hs hg hR L q).aestronglyMeasurable
    (ae_of_all _ (dominated hr ha hs hg hR L q))
  nonzero:=amplitude hr ha hs hg hR L q

def panelSource (u:Sample) (n:ℕ):Lp ℝ 2 (white Key):=∑ i∈trunc n,summand canonical u i

theorem source_limit {u:Sample} (hu:Summable fun i=>u i ^2):
    Tendsto (panelSource u) atTop (𝓝 (isonormal canonical u)):=
  (summand_summable canonical u hu).hasSum.comp trunc_limit

theorem panel_ae (u:Sample) (n:ℕ):(panelSource u n:Sample→ℝ)=ᵐ[white Key]
    SlabPhoton.cylinder (trunc n) u:=partial_ae canonical u (trunc n)

include hs hg hR
theorem center {u:Sample} (hu:Summable fun i=>u i^2):
    let A:=slab hr ha hs hg hR L q
    A.law.mean (A.test (isonormal canonical u))=0:=by
  intro A
  obtain ⟨r,s,t⟩:=weight_limit_ae hr ha hs hg hR L q
  have h:=first_limit
    (fun i=>(projected_meas hr hs hg hR L q a (r i)).aestronglyMeasurable)
    (fun i=>ae_of_all _ (projected_dom hr hs hg hR L q a (r i))) t
    ((source_limit hu).comp s)
  rw [A.expect]
  suffices testMoment (white Key) A.f (isonormal canonical u) 1=0 by rw [this,zero_div]
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun i=>?_ )
  rw [←projected_center hr hs hg hR L q a (r i) (trunc (r i)) u]
  exact integral_congr_ae ((panel_ae u (r i)).symm.mono fun _ a=>by
    simp only [Function.comp_apply,a])

include ha in
theorem projected_four (hb:(∑' k,price m σ g R k)≤C) (e:52192*C*q^2<1)
    (u:Sample) (n:ℕ):
    SmallFour (white Key) (weightProj hr m σ g a L q n) (panelSource u n)
      (risk (52192*C*q^2) (SlabPhoton.cost (trunc n) u)):=by
  have h:=finite_four (cut_law (panels n)) (projected_cont hr hs hg hR L q a)
    ⟨_,fun x=>(le_abs_self _).trans (projected_bound hr hs hg hR L q x a)⟩
    e (fun x y=>curvature hr ha hs hg hR L q x y hb) (smaller (panels n) (trunc n) u)
  have b:trunc n⊆window (panels n):=Finset.Subset.refl _
  simp_rw [retain_power b u,retain_read b u] at h
  exact h.replace (panel_ae u n).symm


end UV.PhotonLimit

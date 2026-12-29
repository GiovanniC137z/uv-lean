import UV.OpticalEndpointLightClamping

/-! Denseness after imposing the full multiplication cost, with no finite-mode or fixed-depth restriction on the intersected form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Free
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable [IsProbabilityMeasure P] (F:Free V P) (D:Other P)


theorem indicator_lift {s:Set Ω} (h:MeasurableSet s) (a:P s≠⊤):
    indicatorConstLp 2 h a (1:ℂ)∈closure (range (F.physical D)):=by
  apply Metric.mem_closure_iff.mpr
  intro ε p
  obtain ⟨v,hv⟩:=F.total.exists_dist_lt (indicatorConstLp 2 h a (1:ℂ)) p
  refine ⟨F.J (F.clamp v),F.liftable D _ (F.clamp_bound v),?_⟩
  exact (F.clamp_dist v h a).trans_lt hv

theorem physical_total:DenseRange (F.physical D):=by
  let U:Submodule ℂ (State P):=(LinearMap.range (F.physical D).toLinearMap).topologicalClosure
  intro x
  change x∈U
  apply Lp.induction (by norm_num) (fun z=>z∈U) _ _ _ x
  · intro c s h m
    rw [Lp.simpleFunc.coe_indicatorConst]
    have q:indicatorConstLp 2 h m.ne c=c • indicatorConstLp 2 h m.ne (1:ℂ):=by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (c:=c) (p:=2) (hs:=h) (hμs:=m.ne),
        indicatorConstLp_coeFn (c:=(1:ℂ)) (p:=2) (hs:=h) (hμs:=m.ne),
        Lp.coeFn_smul c (indicatorConstLp 2 h m.ne (1:ℂ))] with w u v a
      rw [u,a,Pi.smul_apply,v]
      by_cases b:w∈s <;> simp [b]
    rw [q]
    exact U.smul_mem _ (F.indicator_lift D h m.ne)
  · exact fun _ _ _ _ _ a b=>U.add_mem a b
  exact isClosed_closure

end Free

end UV.RadialLight

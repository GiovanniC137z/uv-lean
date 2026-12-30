import UV.SquareClosure

/-! A continuous conditional law of the four hops given their total. The closed bridge is its zero fiber, determined without assigning a probability mass to a null event. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



def label (σ : ℝ) (z : Quad) := (2*σ)⁻¹ • (z.1.1.1+z.1.1.2+z.1.2+z.2)
def bridge (σ : ℝ) (q : V) := triple.map (fun z => hops σ (z,q))
theorem cont_hops (σ : ℝ) : Continuous (hops σ) := by unfold hops z1 z2 z3 z4 U Vv W;fun_prop
instance bridge_prob (σ : ℝ) (q : V) : IsProbabilityMeasure (bridge σ q) :=
  Measure.isProbabilityMeasure_map ((cont_hops σ).comp (continuous_id.prodMk continuous_const)).aemeasurable

theorem label_eq {σ : ℝ} (hs : 0<σ) (z : Quad) : label σ (hops σ z)=z.2 := by
  rw [label,hops_sum,inv_smul_smul₀ (by positivity : 2*σ≠0)]

theorem support {σ : ℝ} (hs : 0<σ) (q : V) : ∀ᵐ z ∂bridge σ q,label σ z=q := by
  apply ae_map_iff ((cont_hops σ).comp (continuous_id.prodMk continuous_const)).aemeasurable
    (measurableSet_eq_fun (by unfold label;fun_prop) measurable_const) |>.mpr
  exact .of_forall (fun z => label_eq hs (z,q))

theorem disintegrate {σ : ℝ} (hs : 0<σ) {f : V → Quad → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hi : Integrable (fun z => f (label σ z) z) (four σ)) :
    (∫ z,f (label σ z) z ∂four σ) = ∫ q, ∫ z,f q z ∂bridge σ q ∂standard := by
  have hp := physical σ
  have hc : Measurable (fun z => f (label σ z) z) :=
    hm.comp ((show Measurable (label σ) by unfold label;fun_prop).prodMk measurable_id)
  rw [←hp.map_eq,integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable,
    iid, integral_prod_symm (fun z => f (label σ (hops σ z)) (hops σ z)) (hp.integrable_comp_of_integrable hi)]
  simp_rw [label_eq hs]
  apply integral_congr_ae
  filter_upwards with q
  exact (integral_map (μ:=triple) (φ:=fun z => hops σ (z,q))
    ((cont_hops σ).comp (continuous_id.prodMk continuous_const)).aemeasurable
    (show Measurable (f q) from hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm

theorem continuous_fiber (σ : ℝ) (f : Quad → ℝ) (hc : Continuous f) {C : ℝ}
    (hb : ∀ z,‖f z‖≤C) : Continuous (fun q => ∫ z,f z ∂bridge σ q) := by
  have he (q : V) : (∫ z,f z ∂bridge σ q) = ∫ z,f (hops σ (z,q)) ∂triple :=
    integral_map ((cont_hops σ).comp (continuous_id.prodMk continuous_const)).aemeasurable
      hc.aestronglyMeasurable
  simp_rw [he]
  refine continuous_of_dominated (bound:=fun _ => C) (fun q => ?_) (fun _ => .of_forall fun _ => hb _)
    (integrable_const _) (.of_forall fun _ => ?_)
  · exact (hc.comp ((cont_hops σ).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · exact hc.comp ((cont_hops σ).comp (continuous_const.prodMk continuous_id))

end UV.ClosedSquare

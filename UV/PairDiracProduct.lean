import UV.PairDiracFiber

/-! Adjoin an independent integrable variable before the absolute
value is integrated. This is used twice, for the spectral parameter
and for proper time. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X Ω : Type} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace Ω]
    {ν : Measure Ω} [SFinite ν] {F : X × ℝ → Ω → Spin}
    {w : ℝ → ℂ} {μ : Measure ℝ}

def layer (w : ℝ → ℂ) (F : X × ℝ → Ω → Spin) (x : X) (p : ℝ × Ω) :=
  w p.1 • F (x,p.1) p.2

omit [SFinite ν] [SecondCountableTopology X] [BorelSpace X] in
theorem layer_meas (h : Uniform ν F) (hw : Measurable w) :
    Measurable (Function.uncurry (layer w F)) := by
  have hm : Measurable (fun p : X × ℝ × Ω => ((p.1,p.2.1),p.2.2)) := by fun_prop
  exact (hw.comp (measurable_fst.comp measurable_snd)).smul (h.1.comp hm)

variable [SFinite μ]

omit [SecondCountableTopology X] [BorelSpace X] in
theorem layer_bound (h : Uniform ν F) (hw : Measurable w) (hi : Integrable w μ) :
    ∃ C : ℝ,0≤C ∧ ∀ x,Integrable (layer w F x) (μ.prod ν) ∧
      (∫ p,‖layer w F x p‖ ∂μ.prod ν)≤C := by
  obtain ⟨A,ha,fa⟩ := h.2.1
  refine ⟨∫ t,‖w t‖*A ∂μ,integral_nonneg fun _ => by positivity,fun x => ?_⟩
  have hm : AEStronglyMeasurable (layer w F x) (μ.prod ν) :=
    ((layer_meas h hw).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hd (t) : (∫ y,‖layer w F x (t,y)‖ ∂ν)≤‖w t‖*A := by
    simp only [layer,norm_smul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (fa (x,t)).2 (norm_nonneg _)
  have ht := hi.norm.mul_const A
  have hk : Integrable (fun t => ∫ y,‖layer w F x (t,y)‖ ∂ν) μ := by
    refine ht.mono' hm.norm.integral_prod_right' (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hd t
  have hj := (integrable_prod_iff hm).mpr
    ⟨ae_of_all _ fun t => (fa (x,t)).1.smul (w t),hk⟩
  exact ⟨hj,(integral_prod _ hj.norm).trans_le (integral_mono hk ht hd)⟩

omit [BorelSpace X] in
theorem layer_uniform (h : Uniform ν F) (hw : Measurable w) (hi : Integrable w μ) :
    Uniform (μ.prod ν) (layer w F) := by
  have ha := layer_bound h hw hi
  refine ⟨layer_meas h hw,ha,?_⟩
  obtain ⟨_,_,hb⟩ := ha
  have he (x) : (∫ p,layer w F x p ∂μ.prod ν)=(∫ t,w t • (∫ y,F (x,t) y ∂ν) ∂μ) := by
    rw [integral_prod _ (hb x).1]
    simp only [layer,integral_smul]
  simp_rw [he]
  obtain ⟨A,_,fa⟩ := h.2.1
  refine continuous_of_dominated (bound:=fun t => ‖w t‖*A) (fun x => ?_)
    (fun x => ae_of_all _ fun t => ?_) (hi.norm.mul_const A) (ae_of_all _ fun t => ?_)
  · exact (hw.smul (h.2.2.comp (show Continuous (fun t : ℝ => (x,t)) by fun_prop)).measurable).aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (fa (x,t)).2) (norm_nonneg _)
  · exact continuous_const.smul (h.2.2.comp (show Continuous (fun y : X => (y,t)) by fun_prop))

end UV.PairPlane.Diagonal

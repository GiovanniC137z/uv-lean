import UV.PairDiracAssembly

/-! Sew the independent charged variables to a photon integral
before taking absolute values. Continuity of the integrated
coefficient only needs almost-everywhere continuity of the routed
data at the parameter of interest. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {X Ω Q : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Q]
    {ν : Measure Ω} [SFinite ν] {μ : Measure Q} [SFinite μ]
    {F : X → Ω → ℂ}

def sew (F : X → Ω → ℂ) (g : Q → X) (P : Q → ℂ) (z : Q × Ω) :=
  P z.1*F (g z.1) z.2

omit [SFinite μ] in
theorem sew_int (h : Bound ν F) {g : Q → X} (hg : Measurable g)
    {P : Q → ℂ} (hp : Measurable P) (hi : Integrable P μ) :
    Integrable (sew F g P) (μ.prod ν) := by
  obtain ⟨hf,A,_,ha⟩ := h
  have hm : AEStronglyMeasurable (sew F g P) (μ.prod ν) :=
    ((hp.comp measurable_fst).mul
      (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun q => (ha (g q)).1.const_mul (P q),?_⟩
  refine (hi.norm.mul_const A).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with q
  simp only [sew,norm_mul,integral_const_mul]
  rw [norm_norm,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ha _).2 (norm_nonneg _)

theorem sew_value (h : Bound ν F) {g : Q → X} (hg : Measurable g)
    {P : Q → ℂ} (hp : Measurable P) (hi : Integrable P μ) :
    (∫ z,sew F g P z ∂μ.prod ν)=(∫ q,P q * (∫ y,F (g q) y ∂ν) ∂μ) := by
  rw [integral_prod _ (sew_int h hg hp hi)]
  simp only [sew,integral_const_mul]

theorem sew_continuousAt {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] {y : Z}
    [TopologicalSpace X] (h : Bound ν F) (hc : Limit ν F)
    {g : Z → Q → X} (hg : ∀ r,Measurable (g r))
    {P : Z → Q → ℂ} (hp : ∀ r,Measurable (P r))
    {B : Q → ℝ} (hb : Integrable B μ) (hd : ∀ r q,‖P r q‖≤B q)
    (hg' : ∀ᵐ q ∂μ,ContinuousAt (fun r => g r q) y)
    (hp' : ∀ᵐ q ∂μ,ContinuousAt (fun r => P r q) y) :
    ContinuousAt (fun r => ∫ z,sew F (g r) (P r) z ∂μ.prod ν) y := by
  have hi (r) : Integrable (P r) μ :=
    hb.mono' (hp r).aestronglyMeasurable (ae_of_all _ (hd r))
  have he (r) := sew_value h (hg r) (hp r) (hi r)
  simp_rw [he]
  obtain ⟨hf,A,ha,H⟩ := h
  refine continuousAt_of_dominated (bound:=fun q => B q*A) (.of_forall fun r => ?_)
    (.of_forall fun r => ae_of_all _ fun q => ?_) (hb.mul_const A) ?_
  · exact ((hp r).mul (hf.stronglyMeasurable.integral_prod_right'.measurable.comp
      (hg r))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hd r q) ((norm_integral_le_integral_norm _).trans (H _).2)
      (norm_nonneg _) ((norm_nonneg _).trans (hd r q))
  filter_upwards [hg',hp'] with q hq hq'
  exact hq'.mul ((show Continuous (fun x => ∫ y,F x y ∂ν) from hc).continuousAt.comp
    (f:=fun r => g r q) hq)

theorem sew_soft [TopologicalSpace X] (h : Bound ν F) (hc : Limit ν F)
    {g : ℝ → Q → X} (hg : ∀ r,Measurable (g r))
    {P : ℝ → Q → ℂ} (hp : ∀ r,Measurable (P r))
    {B : Q → ℝ} (hb : Integrable B μ) (hd : ∀ r q,‖P r q‖≤B q)
    (hg' : ∀ᵐ q ∂μ,ContinuousAt (fun r => g r q) 0)
    (hp' : ∀ᵐ q ∂μ,ContinuousAt (fun r => P r q) 0) :
    ContinuousAt (fun r => ∫ z,sew F (g r) (P r) z ∂μ.prod ν) 0 :=
  sew_continuousAt (y:=0) h hc hg hp hb hd hg' hp'

end UV.PairPlane.Diagonal

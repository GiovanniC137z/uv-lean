import UV.HeatLinkMaxwellProbe
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! Translation of the original independent real Gaussian coordinates.
The reference probability has variance one half in every coordinate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter UV.NextCurvatureLaw UV.ContinueCurvatureGaussian
open scoped ENNReal NNReal Topology
namespace UV.HeatLinkMaxwell

def tilt (h x : ℝ) := exp (2*h*x-h^2)

theorem coordinate_translation (h : ℝ) : sourceGaussianBase.map (fun x : ℝ => x+h) =
    sourceGaussianBase.withDensity (fun x => ENNReal.ofReal (tilt h x)) := by
  rw [sourceGaussianBase_eq_gaussianReal,gaussianReal_map_add_const,zero_add]
  rw [gaussianReal_of_var_ne_zero h (by norm_num),gaussianReal_of_var_ne_zero 0 (by norm_num)]
  rw [←withDensity_mul volume (measurable_gaussianPDF _ _) (by unfold tilt; fun_prop)]
  congr 1
  funext x
  change ENNReal.ofReal (gaussianPDFReal h _ x) = ENNReal.ofReal (gaussianPDFReal 0 _ x)*ENNReal.ofReal (tilt h x)
  rw [←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal,tilt,sub_zero]
  norm_num
  rw [show -(x-h)^2 = -x^2+(2*h*x-h^2) by ring,exp_add]
  ring

private theorem cylinder_tilt {ι : Type*} (h : ι → ℝ) (t : Finset ι) (B : ι → Set ℝ)
    (hm : ∀ i, MeasurableSet (B i)) :
    (∫⁻ X in Set.pi (↑t : Set ι) B, ∏ i ∈ t, ENNReal.ofReal (tilt (h i) (X i))
      ∂Measure.infinitePi (fun _ : ι => sourceGaussianBase)) =
      ∏ i ∈ t, (sourceGaussianBase.map (fun x => x+h i)) (B i) := by
  classical
  let f := fun i : ι => (B i).indicator (fun x : ℝ => ENNReal.ofReal (tilt (h i) x))
  have hf (i : ι) : Measurable (f i) := Measurable.indicator (by unfold tilt; fun_prop) (hm i)
  have hid (X : ι → ℝ) : (Set.pi (↑t : Set ι) B).indicator
      (fun Z => ∏ i ∈ t, ENNReal.ofReal (tilt (h i) (Z i))) X = ∏ i ∈ t, f i (X i) := by
    by_cases hx : X ∈ Set.pi (↑t : Set ι) B
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl (fun i hi => by simp [f,Set.indicator_of_mem (hx i hi)])
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi,Finset.mem_coe,not_forall] at hx
      obtain ⟨i,hi,hn⟩ := hx
      exact (Finset.prod_eq_zero hi (Set.indicator_of_notMem hn _)).symm
  rw [←lintegral_indicator (.pi t.countable_toSet fun i _ => hm i)]
  simp_rw [hid]
  calc
    _ = ∏ i ∈ t, ∫⁻ X : ι → ℝ, f i (X i) ∂Measure.infinitePi (fun _ : ι => sourceGaussianBase) :=
      lintegral_prod_eq_prod_lintegral_of_indepFun t (fun i (X : ι → ℝ) => f i (X i))
        (iIndepFun_infinitePi (μ := fun _ : ι => sourceGaussianBase) hf) (fun i => (hf i).comp (measurable_pi_apply _))
    _ = _ := ?_
  apply Finset.prod_congr rfl
  intro i _
  have he := measurePreserving_eval_infinitePi (fun _ : ι => sourceGaussianBase) i
  calc
    _ = ∫⁻ x, f i x ∂sourceGaussianBase := he.lintegral_comp (hf i)
    _ = _ := by rw [coordinate_translation,withDensity_apply _ (hm i)]; exact lintegral_indicator (hm i) _


theorem finite_tilt_on_cylinder {ι : Type*} (h : ι → ℝ) {s t : Finset ι} (hst : s⊆t)
    (B : ι → Set ℝ) (hm : ∀ i ∈ s, MeasurableSet (B i)) :
    (∫⁻ X in Set.pi (↑s : Set ι) B, ∏ i ∈ t, ENNReal.ofReal (tilt (h i) (X i))
      ∂Measure.infinitePi (fun _ : ι => sourceGaussianBase)) =
      ∏ i ∈ s, (sourceGaussianBase.map (fun x => x+h i)) (B i) := by
  classical
  let C := fun i => if i∈s then B i else Set.univ
  have hC (i : ι) : MeasurableSet (C i) := by by_cases hi : i∈s <;> simp [C,hi,hm]
  have heq : Set.pi (↑s : Set ι) B=Set.pi (↑t : Set ι) C := by
    ext X
    constructor
    · intro hx i _
      by_cases hi : i∈s
      · simpa only [C,if_pos hi] using hx i hi
      · simp [C,hi]
    · intro hx i hi
      have hi' : i∈s := hi
      simpa only [C,if_pos hi'] using hx i (hst hi')
  rw [heq,cylinder_tilt h t C hC]
  haveI (i : ι) : IsProbabilityMeasure (sourceGaussianBase.map (fun x => x+h i)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  calc
    _ = ∏ i ∈ s, (sourceGaussianBase.map (fun x => x+h i)) (C i) :=
      (Finset.prod_subset hst (fun i _ hi => by simp [C,hi])).symm
    _ = _ := Finset.prod_congr rfl fun i hi => by simp [C,hi]


/-- Mass-preserving convergence of positive densities gives convergence on each measurable event. -/
private theorem tilt_set_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {F : ℕ → Ω → ℝ}
    (hf : Integrable f P) (hF : ∀ n, Integrable (F n) P)
    (hp : ∀ X, 0≤f X) (hP : ∀ n X, 0≤F n X)
    (hm : ∫ X, f X ∂P=1) (hM : ∀ n, ∫ X, F n X ∂P=1)
    (hl : ∀ᵐ X ∂P, Tendsto (fun n => F n X) atTop (𝓝 (f X))) (s : Set Ω) :
    Tendsto (fun n => ∫ X in s, F n X ∂P) atTop (𝓝 (∫ X in s, f X ∂P)) := by
  let G := fun n X => min (F n X) (f X)
  have hg (n) : Integrable (G n) P := by
    apply hf.mono' ((hF n).aestronglyMeasurable.inf hf.aestronglyMeasurable)
    exact ae_of_all _ fun X => by
      change ‖min (F n X) (f X)‖≤f X
      rw [Real.norm_of_nonneg (le_min (hP n X) (hp X))]; exact min_le_right _ _
  have ht : Tendsto (fun n => ∫ X, G n X ∂P) atTop (𝓝 (∫ X, f X ∂P)) := by
    apply tendsto_integral_of_dominated_convergence f (fun n => (hg n).aestronglyMeasurable) hf
    · exact fun n => ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (le_min (hP n X) (hp X))]; exact min_le_right _ _
    · filter_upwards [hl] with X h
      simpa only [min_self] using h.min (tendsto_const_nhds (x := f X))
  have hdist (n) : (∫ X, ‖F n X-f X‖ ∂P) = 1+1-2*(∫ X, G n X ∂P) := by
    have he (X) : ‖F n X-f X‖ = F n X+f X-2*G n X := by
      rw [Real.norm_eq_abs]; dsimp [G]
      rcases le_total (F n X) (f X) with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [he]
    rw [integral_sub (show Integrable (fun X => F n X+f X) P from (hF n).add hf) ((hg n).const_mul _),integral_add (hF n) hf,integral_const_mul,hM n,hm]
  have hzero : Tendsto (fun n => ∫ X, ‖F n X-f X‖ ∂P) atTop (𝓝 0) := by
    simp_rw [hdist]
    rw [hm] at ht
    convert tendsto_const_nhds.sub (ht.const_mul 2) using 1
    norm_num
  apply tendsto_setIntegral_of_L1 _ hf (.of_forall hF) _ s
  have hh := (ENNReal.continuous_ofReal.tendsto 0).comp hzero
  simp only [ENNReal.ofReal_zero] at hh
  apply hh.congr
  intro n
  change ENNReal.ofReal (∫ X, ‖F n X-f X‖ ∂P) = _
  rw [ofReal_integral_eq_lintegral_ofReal (show Integrable (fun X => ‖F n X-f X‖) P from ((hF n).sub hf).norm) (ae_of_all _ fun _ => norm_nonneg _)]
  simp only [ofReal_norm_eq_enorm]

def shiftNorm (h : ModeSlot 4 → ℝ) := ∑' i, h i^2

def shiftDensity (h : ModeSlot 4 → ℝ) (L : Sample → ℝ) (X : Sample) :=
  exp (2*L X-shiftNorm h)

theorem gaussian_translation (h : ModeSlot 4 → ℝ) (h2 : Summable (fun i => h i^2))
    (L : Sample → ℝ) (hL : Measurable L)
    (hcut : ∀ᵐ X ∂commonGaussian 4, Tendsto (fun R : ℝ => finiteLinear (readoutSlots R) h X) atTop (𝓝 (L X))) :
    (commonGaussian 4).map (fun X i => X i+h i) =
      (commonGaussian 4).withDensity (fun X => ENNReal.ofReal (shiftDensity h L X)) := by
  classical
  let P := commonGaussian 4
  let S := fun n : ℕ => readoutSlots (n : ℝ) (n := 4)
  let D := fun n (X : Sample) => ∏ i ∈ S n, tilt (h i) (X i)
  let F := shiftDensity h L
  have hS : Tendsto S atTop atTop := readoutSlots_cofinal.comp tendsto_natCast_atTop_atTop
  have hpos (n X) : 0≤D n X := Finset.prod_nonneg (fun _ _ => (exp_pos _).le)
  have hme (n) : Measurable (D n) := Finset.measurable_prod _ (fun i _ => by unfold tilt; fun_prop)
  have hprod (n) (X : Sample) : ENNReal.ofReal (D n X)= ∏ i ∈ S n, ENNReal.ofReal (tilt (h i) (X i)) :=
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)
  have hmass (n) : ∫⁻ X, ENNReal.ofReal (D n X) ∂P=1 := by
    simp_rw [hprod]
    simpa [P,commonGaussian] using finite_tilt_on_cylinder h (Finset.empty_subset (S n))
      (fun _ => Set.univ) (fun _ _ => MeasurableSet.univ)
  have hI (n) : Integrable (D n) P := ⟨(hme n).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hpos n))).mpr (by rw [hmass]; exact ENNReal.one_lt_top)⟩
  have hM (n) : ∫ X, D n X ∂P=1 := by
    have hh := ofReal_integral_eq_lintegral_ofReal (hI n) (ae_of_all _ (hpos n))
    rw [hmass] at hh
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (hpos n)), ENNReal.toReal_one] using congrArg ENNReal.toReal hh
  have law := gaussian_of_aemeasurable_cutoff_limit readoutSlots readoutSlots_cofinal h L hL h2 hcut
  have hg : Integrable (fun X => exp (2*L X)) P := by
    apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ => exp (2*x)) (P.map L)) hL.aemeasurable).mp
    rw [show P.map L = _ from law]; exact integrable_exp_mul_gaussianReal 2
  have hm : (∫ X, exp (2*L X) ∂P)=exp (shiftNorm h) := by
    exact (mgf_gaussianReal law 2).trans (by congr 1; dsimp [shiftNorm]; ring)
  have hF : Integrable F P := by
    change Integrable (fun X => exp (2*L X-shiftNorm h)) P
    simpa only [exp_sub] using hg.div_const (exp (shiftNorm h))
  have htotal : ∫ X, F X ∂P=1 := by simp only [F,shiftDensity,exp_sub,integral_div,hm,div_self (exp_pos _).ne']
  have hdconv : ∀ᵐ X ∂P, Tendsto (fun n => D n X) atTop (𝓝 (F X)) := by
    filter_upwards [hcut] with X hx
    have hc := ((hx.comp tendsto_natCast_atTop_atTop).const_mul 2).sub (h2.hasSum.comp hS)
    have hd (n) : D n X = exp (2*finiteLinear (S n) h X - ∑ i ∈ S n, h i^2) := by
      dsimp only [D,tilt,finiteLinear]
      rw [Finset.mul_sum,←Finset.sum_sub_distrib,exp_sum]
      exact Finset.prod_congr rfl (fun _ _ => by rw [mul_assoc])
    simp_rw [hd]
    exact continuous_exp.continuousAt.tendsto.comp hc
  change (Measure.infinitePi (fun _ : ModeSlot 4 => sourceGaussianBase)).map _ = _
  rw [Measure.infinitePi_map_pi (fun _ : ModeSlot 4 => sourceGaussianBase)
    (f := fun i (x : ℝ) => x+h i) (fun i => measurable_id.add_const (h i))]
  haveI (i : ModeSlot 4) : IsProbabilityMeasure (sourceGaussianBase.map (fun x => x+h i)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Eq.symm
  apply Measure.eq_infinitePi
  intro s B hB
  let E := Set.pi (↑s : Set (ModeSlot 4)) B
  have hE : MeasurableSet E := .pi s.countable_toSet hB
  let target := ∏ i ∈ s, (sourceGaussianBase.map (fun x => x+h i)) (B i)
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal (∫ X in E, D n X ∂P)=target := by
    filter_upwards [tendsto_atTop.mp hS s] with n hn
    rw [ofReal_integral_eq_lintegral_ofReal (hI n).restrict (ae_of_all _ (hpos n))]
    simp_rw [hprod]
    exact finite_tilt_on_cylinder h hn B hB
  have hc := tilt_set_limit hF hI (fun _ => (exp_pos _).le) hpos htotal hM hdconv E
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp hc
  have ht : Tendsto (fun n => ENNReal.ofReal (∫ X in E, D n X ∂P)) atTop (𝓝 target) :=
    tendsto_const_nhds.congr' (hev.mono (fun _ hh => hh.symm))
  have htarget := tendsto_nhds_unique hlim ht
  change (P.withDensity (fun X => ENNReal.ofReal (F X))) E = target
  rw [withDensity_apply _ hE,←ofReal_integral_eq_lintegral_ofReal hF.restrict (ae_of_all _ (fun _ => (exp_pos _).le))]
  exact htarget


end UV.HeatLinkMaxwell

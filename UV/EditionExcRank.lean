import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! The positive short-excursion operator on a real Gaussian one-photon
space, with trace given by summing in an arbitrary countable Hilbert basis. -/
noncomputable section
namespace UV.ExcRank
open MeasureTheory Set ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → H}

def tensor (x : H) := (innerSL ℝ x).smulRight x

omit [CompleteSpace H] in
theorem cont : Continuous (tensor (H:=H)) := by
  change Continuous (fun x : H => smulRightL ℝ H H (innerSL ℝ x) x)
  fun_prop

def op (μ : Measure Ω) (u : Ω → H) := ∫ w, tensor (u w) ∂μ

omit [CompleteSpace H] in
theorem rank_int (hu : AEStronglyMeasurable u μ) (hi : Integrable (fun w => ‖u w‖^2) μ) :
    Integrable (fun w => tensor (u w)) μ := by
  apply hi.mono' (cont.comp_aestronglyMeasurable hu)
  filter_upwards with w
  rw [tensor,norm_smulRight_apply,innerSL_apply_norm,sq]

theorem diagonal (hu : AEStronglyMeasurable u μ) (hi : Integrable (fun w => ‖u w‖^2) μ)
    (v : H) : ⟪v,op μ u v⟫ = ∫ w, ⟪u w,v⟫^2 ∂μ := by
  have hi' := rank_int hu hi
  rw [op,integral_apply hi']
  have h : Integrable (fun w => tensor (u w) v) μ :=
    (apply ℝ H v).integrable_comp hi'
  rw [← integral_inner h]
  apply integral_congr_ae
  filter_upwards with w
  rw [tensor,smulRight_apply,innerSL_apply,real_inner_smul_right,real_inner_comm v,sq]

theorem tr {I : Type*} [Countable I] (B : HilbertBasis I ℝ H)
    (hu : AEStronglyMeasurable u μ) (hi : Integrable (fun w => ‖u w‖^2) μ) :
    (∀ v, 0 ≤ ⟪v,op μ u v⟫) ∧
    HasSum (fun i => ⟪B i,op μ u (B i)⟫) (∫ w, ‖u w‖^2 ∂μ) := by
  constructor
  · intro v
    rw [diagonal hu hi]
    exact integral_nonneg fun _ => sq_nonneg _
  simp_rw [diagonal hu hi]
  let f (i : I) (w : Ω) := ⟪u w,B i⟫^2
  have h (w : Ω) : HasSum (fun i => f i w) (‖u w‖^2) := by
    simpa only [f,sq,real_inner_comm (B _) (u w),real_inner_self_eq_norm_sq] using
      B.hasSum_inner_mul_inner (u w) (u w)
  apply hasSum_integral_of_dominated_convergence (F:=f) f
  · intro i
    exact (show Continuous (fun y : H => ⟪y,B i⟫^2) by fun_prop).comp_aestronglyMeasurable hu
  · exact fun i => ae_of_all _ fun w => le_of_eq (Real.norm_of_nonneg (sq_nonneg _))
  · exact ae_of_all _ fun w => (h w).summable
  · exact hi.congr (ae_of_all _ fun w => (h w).tsum_eq.symm)
  · exact ae_of_all _ h

/-- The average ranges over the fixed history, the independent
short-duration law, and the pinned path. -/
theorem short_trace {I : Type*} [Countable I] (B : HilbertBasis I ℝ H)
    {t C : ℝ} (ht : 0≤t) (hc : 0≤C)
    (η : Measure ℝ) [SFinite η] (hη : ∀ᵐ T ∂η, 0≤T) (h₁ : Integrable id η)
    [IsProbabilityMeasure μ] (u : ℝ × ℝ × Ω → H)
    (hu : AEStronglyMeasurable u ((volume.restrict (Ioc (0:ℝ) t)).prod (η.prod μ)))
    (hb : ∀ s ∈ Ioc (0:ℝ) t, ∀ᵐ T ∂η,
      (∫⁻ w, ENNReal.ofReal (‖u (s,T,w)‖^2) ∂μ) ≤ ENNReal.ofReal (4*C*T)) :
    let law := (volume.restrict (Ioc (0:ℝ) t)).prod (η.prod μ)
    let M := op law u
    Integrable (fun p => tensor (u p)) law ∧
    (∀ v, 0 ≤ ⟪v,M v⟫) ∧
    Summable (fun i => ⟪B i,M (B i)⟫) ∧
    (∑' i, ⟪B i,M (B i)⟫) ≤ 4*t*C*(∫ T, T ∂η) := by
  intro law M
  have hme : AEStronglyMeasurable (fun p => ‖u p‖^2) law := (show Continuous (fun y : H => ‖y‖^2) by fun_prop).comp_aestronglyMeasurable hu
  have hf : AEMeasurable (fun p => ENNReal.ofReal (‖u p‖^2)) law :=
    hme.aemeasurable.ennreal_ofReal
  have h : (∫⁻ p, ENNReal.ofReal (‖u p‖^2) ∂law) ≤ ENNReal.ofReal (4*t*C*(∫ T, T ∂η)) := by
    rw [lintegral_prod _ hf]
    have hh : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
        AEMeasurable (fun q => ENNReal.ofReal (‖u (s,q)‖^2)) (η.prod μ) := by
      obtain ⟨g,hg,heq⟩ := hf
      filter_upwards [Measure.ae_ae_eq_curry_of_prod heq] with s hs
      exact ⟨_,hg.comp (measurable_const.prodMk measurable_id),hs⟩
    trans ∫⁻ _ in Ioc (0:ℝ) t, ∫⁻ T, ENNReal.ofReal (4*C*T) ∂η
    · apply lintegral_mono_ae
      filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with s hs hst
      rw [lintegral_prod _ hs]
      exact lintegral_mono_ae (hb s hst)
    · have hnt : 0 ≤ ∫ T, T ∂η := integral_nonneg_of_ae hη
      have hy : Integrable (fun T => 4*C*T) η := h₁.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hy (by
        filter_upwards [hη] with T hT; exact mul_nonneg (by positivity) hT),
        integral_const_mul,setLIntegral_const,Real.volume_Ioc,sub_zero,
        ←ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (by congr 1; ring)
  have nn : 0 ≤ᵐ[law] fun p => ‖u p‖^2 := ae_of_all _ fun _ => sq_nonneg _
  have hi := (lintegral_ofReal_ne_top_iff_integrable hme nn).mp
    (h.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hp,hs⟩ := tr B hu hi
  refine ⟨rank_int hu hi,hp,hs.summable,?_⟩
  rw [hs.tsum_eq]
  rw [←ofReal_integral_eq_lintegral_ofReal hi nn] at h
  have hnt : 0 ≤ ∫ T, T ∂η := integral_nonneg_of_ae hη
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end UV.ExcRank

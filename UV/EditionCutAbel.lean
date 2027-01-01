import UV.EditionCutDiff

/-! From equality on the open-threshold cut to equality on the closed
Abel triangle. Right differentiation puts back every diagonal atom. -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass
open scoped Topology
variable {R : ℝ} {c d D : ℝ → ℝ → ℝ}

def test (ν : Measure ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :=
  ∫ v in Icc 0 x, f x v ∂ν

theorem test_reg (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hf : ContinuousOn (Function.uncurry D) (triangle R)) :
    IntegrableOn (test ν D) (Icc 0 R) ∧
    ∀ x ∈ Ico 0 R, ContinuousWithinAt (test ν D) (Ioi x) x := by
  let S := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hs : IsClosed S := isClosed_le continuous_snd continuous_fst
  let F := S.indicator (Function.uncurry D)
  have hF : Integrable F ((volume.restrict (Icc 0 R)).prod (ν.restrict (Icc 0 R))) := by
    rw [Measure.prod_restrict]
    apply (integrable_indicator_iff hs.measurableSet).mpr
    unfold IntegrableOn
    rw [Measure.restrict_restrict hs.measurableSet,inter_comm]
    exact hf.integrableOn_compact (triCompact R)
  have left (y : ℝ) (hy : y ∈ Icc 0 R) :
      (∫ v in Icc 0 R, F (y,v) ∂ν) = test ν D y := by
    have he : (fun v => F (y,v)) = (Iic y).indicator (D y) := by
      funext v; simp [F,S,indicator]
    rw [he,setIntegral_indicator measurableSet_Iic,
      show Icc 0 R ∩ Iic y = Icc 0 y by ext; simp; grind]
    rfl
  refine ⟨hF.integral_prod_left.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy using left y hy),?_⟩
  intro x hx
  have hx' : x ∈ Icc 0 R := ⟨hx.1,hx.2.le⟩
  have ev : ∀ᶠ y in 𝓝[>] x, y ∈ Icc 0 R := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y h h'
    exact ⟨le_trans hx.1 (le_of_lt h),le_of_lt h'⟩
  obtain ⟨B,hB⟩ := (triCompact R).exists_bound_of_continuousOn hf
  have hm (y : ℝ) (hy : y ∈ Icc 0 R) :
      AEStronglyMeasurable (fun v => F (y,v)) (ν.restrict (Icc 0 R)) := by
    have he : (fun v => F (y,v)) = (Iic y).indicator (D y) := by
      funext v; simp [F,S,indicator]
    rw [he,aestronglyMeasurable_indicator_iff measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,
      show Iic y ∩ Icc 0 R = Icc 0 y by ext; simp; grind]
    exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv =>
      ⟨⟨hy,Icc_subset_Icc_right hy.2 hv⟩,hv.2⟩)).aestronglyMeasurable measurableSet_Icc
  have hb : ∀ᶠ y in 𝓝[>] x, ∀ᵐ v ∂ν.restrict (Icc 0 R), ‖F (y,v)‖ ≤ |B| := by
    filter_upwards [ev] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    by_cases h : (y,v) ∈ S
    · rw [show F (y,v) = _ from indicator_of_mem h _]
      exact (hB _ ⟨⟨hy,hv⟩,h⟩).trans (le_abs_self B)
    · simp [F,h]
  have hl : ∀ᵐ v ∂ν.restrict (Icc 0 R), Tendsto (fun y => F (y,v)) (𝓝[>] x) (𝓝 (F (x,v))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rcases le_or_gt v x with h|h
    · have ht : Tendsto (fun y => (y,v)) (𝓝[>] x) (𝓝[triangle R] (x,v)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · exact (continuous_id.prodMk continuous_const).continuousWithinAt
        · filter_upwards [ev,self_mem_nhdsWithin] with y hy hy'
          exact ⟨⟨hy,hv⟩,h.trans (le_of_lt hy')⟩
      have h₁ := (hf (x,v) ⟨⟨hx',hv⟩,h⟩).tendsto.comp ht
      rw [show F (x,v) = _ from indicator_of_mem (show (x,v) ∈ S from h) _]
      apply h₁.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (indicator_of_mem (show (y,v) ∈ S from h.trans (le_of_lt hy)) _).symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
      simp [F,S,h.not_ge,not_le.mpr (show y<v from hy)]
  have t := tendsto_integral_filter_of_dominated_convergence (μ:=ν.restrict (Icc 0 R))
    (F:=fun y v => F (y,v)) (f:=fun v => F (x,v)) (fun _ => |B|)
      (ev.mono hm) hb (integrable_const _) hl
  rw [left x hx'] at t
  exact t.congr' (ev.mono left)

theorem abel_zero (νp νn : Measure ℝ) [IsFiniteMeasure νp] [IsFiniteMeasure νn]
    (hc : ContinuousOn (Function.uncurry c) (triangle R))
    (hd : ContinuousOn (Function.uncurry d) (triangle R))
    (h : ∀ v ∈ Icc 0 R, ∀ y ∈ Ioo v R, HasDerivAt (fun z => c z v) (d y v) y)
    (hz : ∀ y ∈ Icc 0 R, (∫ v in Ico 0 y, cut c y v ∂νp) =
      ∫ v in Ico 0 y, cut c y v ∂νn)
    (x : ℝ) (hx : x ∈ Ico 0 R) :
    (∫ v in Icc 0 x, J (coeff c d) x v ∂νp) = ∫ v in Icc 0 x, J (coeff c d) x v ∂νn := by
  have hs (y : ℝ) (hy : y ∈ Icc 0 R) :
      (∫ v in Icc 0 y, form c y v ∂νp) = ∫ v in Icc 0 y, form c y v ∂νn := by
    rw [←smooth νp hc hy,←smooth νn hc hy]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [hz t (Icc_subset_Icc_right hy.2 ht)]
  have hf : ContinuousOn (Function.uncurry (form c)) (triangle R) :=
    (continuous_fst.sub continuous_snd).continuousOn.mul (control hc continuous_id id_bound).2
  have hj : ContinuousOn (Function.uncurry (J (coeff c d))) (triangle R) :=
    (control (coeff_cont hc hd) (f:=fun _ => 1) continuous_const (by simp)).2
  let f := fun y => test νp (J (coeff c d)) y - test νn (J (coeff c d)) y
  have eq (y : ℝ) (hy : y ∈ Icc 0 R) : (∫ t in (0:ℝ)..y, f t) = 0 := by
    have e := volterra_measure νp νn hf hj (deriv_form hc hd h) hs y hy
    rw [intervalIntegral.integral_of_le hy.1,←integral_Icc_eq_integral_Ioc]
    simpa [f,test,form] using e.symm
  obtain ⟨hip,hcp⟩ := test_reg νp hj
  obtain ⟨hin,hcn⟩ := test_reg νn hj
  have hi : IntegrableOn f (Icc 0 R) := hip.integrable.sub hin.integrable
  have ev : Icc 0 R ∈ 𝓝[>] x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y h h'
    exact ⟨le_trans hx.1 (le_of_lt h),le_of_lt h'⟩
  have hh : HasDerivWithinAt (fun y => ∫ t in (0:ℝ)..y, f t) (f x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr (hi.mono_set
        (Icc_subset_Icc_right hx.2.le)))
      ⟨_,ev,hi.integrable.aestronglyMeasurable⟩ ((hcp x hx).sub (hcn x hx))
  have h0 : HasDerivWithinAt (fun _ => (0:ℝ)) (f x) (Ici x) x := by
    apply hh.congr_of_eventuallyEq_of_mem _ (show x ∈ Ici x by simp)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y h h'
    exact (eq y ⟨le_trans hx.1 h,le_of_lt h'⟩).symm
  apply sub_eq_zero.mp
  exact (h0.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
    ((hasDerivWithinAt_const x (Ici x) 0).derivWithin (uniqueDiffWithinAt_Ici x))

end UV.EditionCut

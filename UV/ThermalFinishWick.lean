import UV.ThermalFinishPartition

/-! Finite lists of sampled scalar and transverse fields may include
repetitions. Their Wick covariance is the integral of the common-depth
Fourier sewing, including the self-contractions. -/
noncomputable section
open MeasureTheory Set UV.WilsonCharge
open scoped RealInnerProductSpace
namespace UV.SectorPlane.Instantaneous

/-- The transverse factorization recovers the projector itself. -/
theorem projector_gram (p : Spatial) (i j : Fin 3) :
    ∑ a, orderedSpatialProjector a i p * orderedSpatialProjector a j p =
      orderedSpatialProjector i j p := by
  let K := (ℝ ∙ p)ᗮ
  let u := spectralMarkSpatialUnit i
  let v := spectralMarkSpatialUnit j
  have he (k a : Fin 3) : orderedSpatialProjector a k p =
      (K.starProjection (spectralMarkSpatialUnit k).val) a := by
    simp [orderedSpatialProjector,spectralMarkSpatialUnit,K,EuclideanSpace.inner_single_left]
  have hi := K.inner_starProjection_left_eq_right u.val (K.starProjection v.val)
  rw [K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v.val)] at hi
  change _ = ⟪u.val,K.starProjection v.val⟫
  simp_rw [he i,he j]
  simpa only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm] using hi

def line (δ : Fin 3 → ℝ) (b : ℝ) (i j : Port) (s t : Site) (w : OrderedTorusTransfer) :=
  ∑ k, ⟪raw δ b i k s w,raw δ b j k t w⟫

variable {δ : Fin 3 → ℝ} {d b : ℝ} (hd : 0 < d) (hδ : ∀ i, d ≤ δ i) (hb : 0 ≤ b)

theorem line_measurable (δ : Fin 3 → ℝ) (b : ℝ) (i j : Port) :
    Measurable (fun z : Site × Site × OrderedTorusTransfer => line δ b i j z.1 z.2.1 z.2.2) := by
  apply Finset.measurable_sum
  intro k _
  have h1 := (raw_measurable δ b i k).comp
    (show Measurable (fun z : Site × Site × OrderedTorusTransfer => (z.1,z.2.2)) from
      measurable_fst.prodMk measurable_snd.snd)
  have h2 := (raw_measurable δ b j k).comp
    (show Measurable (fun z : Site × Site × OrderedTorusTransfer => z.2) from measurable_snd)
  simp only [Function.comp_def,Function.uncurry] at h1 h2
  exact (continuous_fst.inner continuous_snd).measurable.comp (h1.prodMk h2)

include hd hδ hb in
theorem line_gram (i j : Port) (s t : Site) :
    Integrable (line δ b i j s t) orderedTorusTransferMeasure ∧
    (∫ w, line δ b i j s t w ∂orderedTorusTransferMeasure) =
      ⟪feature hd hδ hb i s,feature hd hδ hb j t⟫ := by
  let f := feature hd hδ hb i s
  let g := feature hd hδ hb j t
  let a := fun k w => ⟪raw δ b i k s w,raw δ b j k t w⟫
  have ha (k : Port) : (fun w => ⟪f k w,g k w⟫) =ᵐ[orderedTorusTransferMeasure] a k := by
    filter_upwards [(raw_mem hd hδ hb i k s).coeFn_toLp,(raw_mem hd hδ hb j k t).coeFn_toLp] with w h1 h2
    exact congrArg₂ (inner ℝ) h1 h2
  have hl (k) := (L2.integrable_inner (𝕜:=ℝ) (f k) (g k)).congr (ha k)
  refine ⟨integrable_finset_sum _ (fun k _ => hl k),?_⟩
  unfold line
  rw [integral_finset_sum _ (fun k _ => hl k),PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => (integral_congr_ae (ha k).symm).trans (L2.inner_def _ _).symm

theorem ElectricLaw.wick {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ElectricLaw hd hδ hb) (i : ι → Port) (s : ι → Site) :
    OSWickMoments W.ν (fun a z => W.Z (i a) (s a) z)
      (fun a c => ∫ w, line δ b (i a) (i c) (s a) (s c) w ∂orderedTorusTransferMeasure) := by
  let Y := fun z a => W.Z (i a) (s a) z
  have hY : Measurable Y := measurable_pi_lambda _ fun a =>
    (W.measurable (i a)).comp ((measurable_const (a:=s a)).prodMk measurable_id)
  have hw := osPositiveFiniteLaw_wick (formCovariance Forms) (fun a => feature hd hδ hb (i a) (s a))
  rw [←W.marginal i s] at hw
  let p := fun l => osMonomial (fun (a : ι) (v : ι → ℝ) => v a) l
  have hp (l) : Measurable (p l) := by
    induction l with
    | nil => exact measurable_const
    | cons a l ih => exact (measurable_pi_apply a).mul ih
  constructor
  · intro l
    exact (hw.integrable l).comp_aemeasurable hY.aemeasurable
  · intro n l hl
    apply (integral_map hY.aemeasurable (hp l).aestronglyMeasurable).symm.trans
    simp_rw [(line_gram hd hδ hb _ _ _ _).2]
    exact hw.moment n l hl

private theorem raw_bound (i k : Port) (s : Site) (w : OrderedTorusTransfer) :
    ‖raw δ b i k s w‖ ≤ Real.sqrt (b*(kind i).torusLine δ s.1 w)*(2+|s.2.1|) := by
  have hw (p x) : ‖OrderedTwoBandPath.spatialWave p x‖ = 1 := by
    simp [OrderedTwoBandPath.spatialWave,Complex.norm_exp,Complex.mul_re]
  simp only [raw,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (factor_bound _ _ _ _ _) (Real.sqrt_nonneg _)

include hb in
theorem line_bound (i j : Port) (r : Depth) (x y : TwoBandPoint) (w : OrderedTorusTransfer)
    {T : ℝ} (hx : |x.1| ≤ T) (hy : |y.1| ≤ T) :
    ‖line δ b i j (r,x) (r,y) w‖ ≤
      (Fintype.card Port:ℝ)*b*(2+T)^2*(kind i).torusLine δ r w := by
  have hT := (abs_nonneg _).trans hx
  have hb' := mul_nonneg hb ((kind i).torusLine_nonneg δ r w)
  by_cases h : kind i = kind j
  · let S := Real.sqrt (b*(kind i).torusLine δ r w)
    have h1 (k) : ‖raw δ b i k (r,x) w‖ ≤ S*(2+T) :=
      (raw_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left (by simpa using hx) (Real.sqrt_nonneg _))
    have h2 (k) : ‖raw δ b j k (r,y) w‖ ≤ S*(2+T) := by
      apply (raw_bound _ _ _ _).trans
      rw [←h]
      exact mul_le_mul_of_nonneg_left (by simpa using hy) (Real.sqrt_nonneg _)
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun k _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul (h1 k) (h2 k) (norm_nonneg _) (by unfold S; positivity)))).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←sq,mul_pow,S,Real.sq_sqrt hb']
    ring
  · have hz (k) : ⟪raw δ b i k (r,x) w,raw δ b j k (r,y) w⟫ = 0 := by
      cases i <;> cases j <;> cases k <;> simp [raw,portFactor,kind] at h ⊢
    simp only [line,hz,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg (by positivity) ((kind i).torusLine_nonneg δ r w)

end UV.SectorPlane.Instantaneous

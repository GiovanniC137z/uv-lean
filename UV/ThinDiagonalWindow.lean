import UV.ContinueThinCurrentKernel

/-! Exact diagonal overlap after the arclength substitution. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV

open private thinDiagonal_projection thinEdgeChart_joint_measurable thinEdgeChart_norm_bound
  from UV.ContinueThinCurrentKernel

theorem thin_overlap (K : ThinCurrentPlane → ℂ) (e : ThinCurrentSegment)
    {R : ℝ} (hr : 0<R) (z : ℝ) :
    (∫ u in Ioo 0 e.length,thinEdgeChart K e e R u z)=
    (Ioo (-(R*e.length)) (R*e.length)).indicator
      (fun w => (e.length - |w|/R) • K (w • e.tangent)) z := by
  let s := Ioo (-(z/R)) (e.length-z/R)
  have eq : (fun u => thinEdgeChart K e e R u z) =
      s.indicator (fun _ => K (z • e.tangent)) := by
    funext u
    have ht := thinDiagonal_projection e u
    have he : z/R - -u ∈ Ioo 0 e.length ↔ u∈s := by
      simp only [s,mem_Ioo]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    simp only [thinEdgeChart,ht.1,ht.2,he,smul_zero,add_zero,Set.indicator]
  rw [eq,setIntegral_indicator measurableSet_Ioo,Ioo_inter_Ioo,setIntegral_const,
    Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal']
  have len : min e.length (e.length-z/R) - max 0 (-(z/R)) = e.length - |z|/R := by
    rcases le_total 0 z with h|h
    · have hq := div_nonneg h hr.le
      rw [abs_of_nonneg h,min_eq_right (by linarith),max_eq_left (by linarith)]
      ring
    · have hq := div_nonpos_of_nonpos_of_nonneg h hr.le
      rw [abs_of_nonpos h,min_eq_left (by linarith),max_eq_right (by linarith)]
      ring
  rw [len]
  have hb : z∈Ioo (-(R*e.length)) (R*e.length) ↔ 0 < e.length-|z|/R := by
    rw [mem_Ioo,sub_pos,div_lt_iff₀ hr,mul_comm e.length,abs_lt]
  by_cases hz : z∈Ioo (-(R*e.length)) (R*e.length)
  · rw [max_eq_left (hb.mp hz).le,indicator_of_mem hz]
  · rw [max_eq_right (le_of_not_gt (mt hb.mpr hz)),zero_smul,indicator_of_notMem hz]



theorem thin_diagonal_identity {K : ThinCurrentPlane → ℂ} (hK : Continuous K)
    {dom : ℝ → ℝ} (hdom : ∀ x z, |z| ≤ ‖x‖ → ‖K x‖ ≤ dom z)
    (hi : Integrable dom) (e : ThinCurrentSegment) {R : ℝ} (hr : 0<R) :
    thinEdgeNormalizedPair K e e R =
    ∫ z in Ioo (-(R*e.length)) (R*e.length), (e.length-|z|/R) • K (z • e.tangent) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 e.length)
  haveI : IsFiniteMeasure μ :=
    ⟨by unfold μ;rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hj : Integrable (Function.uncurry (thinEdgeChart K e e R)) (μ.prod volume) :=
    (hi.comp_snd μ).mono' (thinEdgeChart_joint_measurable K hK e e R).aestronglyMeasurable
      (Eventually.of_forall fun p => thinEdgeChart_norm_bound hdom e e R p.1 p.2)
  rw [thinEdgeNormalizedPair,integral_integral_swap hj]
  change (∫ z : ℝ, ∫ u in Ioo 0 e.length,thinEdgeChart K e e R u z) = _
  simp_rw [thin_overlap K e hr]
  rw [integral_indicator measurableSet_Ioo]

theorem thin_diagonal_limit {K : ThinCurrentPlane → ℂ} (hK : Continuous K)
    {dom : ℝ → ℝ} (hdom : ∀ x z, |z| ≤ ‖x‖ → ‖K x‖ ≤ dom z)
    (hi : Integrable dom) (e : ThinCurrentSegment) :
    Tendsto (fun R => (e.multiplicity:ℝ)^2 •
      ∫ z in Ioo (-(R*e.length)) (R*e.length), (e.length-|z|/R) • K (z • e.tangent))
      atTop (𝓝 (((e.multiplicity:ℝ)^2*e.length) • ∫ z : ℝ, K (z • e.tangent))) := by
  rw [mul_smul]
  apply (tendsto_const_nhds.smul (thinEdgeNormalizedPair_tendsto_diagonal hK hdom hi e)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [thin_diagonal_identity hK hdom hi e hR]

end UV

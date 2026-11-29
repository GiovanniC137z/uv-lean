import UV.ContinueTwoBandFourierKernelSeries
import UV.ContinueTwoBandFourierCycleSource

/-! The finite-volume Schur trace is an absolutely convergent sum of
individual Wilson paths. The adjoint hop reverses both the endpoints
and the lift, so every winding label has the directed orientation. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace UV.SectorPlane

abbrev TwoBandWinding := ℤ × ℤ × ℤ

def twoBandSlabWindingHop (upper : Bool) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g σ L₁ L₂ L₃ : ℝ) (w : TwoBandWinding) (x y : TwoBandPoint) : ℂ := by
  classical
  exact if x.2 ∈ twoBandTorusCell L₁ L₂ L₃ ∧ y.2 ∈ twoBandTorusCell L₁ L₂ L₃ then
    twoBandSlabTemporalFactor upper φ m q x y *
      (if upper then twoBandWindingHop A q g σ L₁ L₂ L₃ y.1 x.2 y.2 w
        else conj (twoBandWindingHop A q g σ L₁ L₂ L₃ y.1 y.2 x.2 (-w)))
    else 0

set_option maxHeartbeats 800000 in
private theorem winding_measurable (upper : Bool)
    {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) (m q g σ L₁ L₂ L₃ : ℝ) (w : TwoBandWinding) :
    Measurable (fun p : TwoBandPoint × TwoBandPoint => twoBandSlabWindingHop upper A φ m q g σ L₁ L₂ L₃ w p.1 p.2) := by
  have hc := twoBand_torus_cell_measurable L₁ L₂ L₃
  apply Measurable.ite ((hc.preimage (measurable_snd.comp measurable_fst)).inter
    (hc.preimage (measurable_snd.comp measurable_snd))) _ measurable_const
  let back : TwoBandPoint × TwoBandPoint → ℝ × Spatial × Spatial := fun p => (p.2.1,p.2.2,p.1.2)
  let forward : TwoBandPoint × TwoBandPoint → ℝ × Spatial × Spatial := fun p => (p.2.1,p.1.2,p.2.2)
  have hback : Measurable back := by unfold back; fun_prop
  have hforward : Measurable forward := by unfold forward; fun_prop
  have hB := Complex.continuous_conj.measurable.comp ((twoBand_winding_hop_measurable hA q g σ L₁ L₂ L₃ (-w)).comp hback)
  have hF := (twoBand_winding_hop_measurable hA q g σ L₁ L₂ L₃ w).comp hforward
  have hf : Measurable (fun p : TwoBandPoint × TwoBandPoint =>
      if upper then twoBandWindingHop A q g σ L₁ L₂ L₃ p.2.1 p.1.2 p.2.2 w
      else conj (twoBandWindingHop A q g σ L₁ L₂ L₃ p.2.1 p.2.2 p.1.2 (-w))) := by
    cases upper
    · exact hB
    · exact hF
  exact (twoBand_slab_temporal_factor_measurable upper hφ m q).mul hf

private theorem winding_estimate (upper : Bool) (A : TwoBandPoint → Spatial →L[ℝ] ℝ) (φ : TwoBandPoint → ℝ)
    {m : ℝ} (hm : 0 ≤ m) (q g : ℝ) {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁)
    (h₂ : 0 < L₂) (h₃ : 0 < L₃) : ∃ F : TwoBandWinding → ℝ, Summable F ∧ ∀ w,
      0 ≤ F w ∧ ∀ x y, ‖twoBandSlabWindingHop upper A φ m q g σ L₁ L₂ L₃ w x y‖ ≤ F w := by
  obtain ⟨F,hF,hb⟩ := twoBand_winding_gaussian_bound A q g hσ h₁ h₂ h₃ (2*(L₁+L₂+L₃))
  refine ⟨fun w => |F w| + |F (-w)|,hF.abs.add ((Equiv.neg TwoBandWinding).summable_iff.mpr hF.abs),?_⟩
  intro w
  refine ⟨by positivity,fun x y => ?_⟩
  unfold twoBandSlabWindingHop
  by_cases hxy : x.2 ∈ twoBandTorusCell L₁ L₂ L₃ ∧ y.2 ∈ twoBandTorusCell L₁ L₂ L₃
  · rw [if_pos hxy,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (twoBand_slab_temporal_factor_norm upper φ hm q x y)).trans
    have hx := twoBand_torus_cell_norm hxy.1
    have hy := twoBand_torus_cell_norm hxy.2
    cases upper
    · change ‖conj (twoBandWindingHop A q g σ L₁ L₂ L₃ y.1 y.2 x.2 (-w))‖ ≤ _
      rw [RCLike.norm_conj]
      exact (hb y.1 y.2 x.2 ((norm_sub_le _ _).trans (by linarith)) (-w)).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    · exact (hb y.1 x.2 y.2 ((norm_sub_le _ _).trans (by linarith)) w).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [if_neg hxy,norm_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem twoBand_slab_winding_hasSum (upper : Bool) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g : ℝ) {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁)
    (h₂ : 0 < L₂) (h₃ : 0 < L₃) (x y : TwoBandPoint) :
    HasSum (fun w => twoBandSlabWindingHop upper A φ m q g σ L₁ L₂ L₃ w x y)
      (twoBandSlabHopKernel upper A φ m q g σ L₁ L₂ L₃ x y) := by
  by_cases hc : x.2 ∈ twoBandTorusCell L₁ L₂ L₃ ∧ y.2 ∈ twoBandTorusCell L₁ L₂ L₃
  · have hbase (t : ℝ) (a b : Spatial) :
        HasSum (fun w => twoBandWindingHop A q g σ L₁ L₂ L₃ t a b w) (twoBandPeriodizedHop A q g σ L₁ L₂ L₃ t a b) := by
      obtain ⟨F,hF,hb⟩ := twoBand_winding_gaussian_bound A q g hσ h₁ h₂ h₃ ‖b-a‖
      exact (hF.of_norm_bounded (hb t a b le_rfl)).hasSum
    simp only [twoBandSlabWindingHop,twoBandSlabHopKernel,if_pos hc,twoBandDirectedSlabHop]
    apply HasSum.mul_left (twoBandSlabTemporalFactor upper φ m q x y)
    cases upper
    · exact Complex.hasSum_conj'.mpr ((Equiv.neg TwoBandWinding).hasSum_iff.mpr (hbase _ _ _))
    · exact hbase _ _ _
  · simp only [twoBandSlabWindingHop,twoBandSlabHopKernel,if_neg hc,hasSum_zero]

def twoBandSlabWindingExpansion (upper : Bool) {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    SlabKernel.Expansion TwoBandWinding (twoBandBoundedSlabHop upper hA hφ hm q g hσ h₁ h₂ h₃) :=
  let h := winding_estimate upper A φ hm q g hσ h₁ h₂ h₃
  { term := fun w => ⟨twoBandSlabWindingHop upper A φ m q g σ L₁ L₂ L₃ w,
      winding_measurable upper hA hφ _ _ _ _ _ _ _ w,h.choose w,(h.choose_spec.2 w).1,(h.choose_spec.2 w).2⟩
    summable_bound := h.choose_spec.1
    hasSum := twoBand_slab_winding_hasSum upper A φ m q g hσ h₁ h₂ h₃ }

theorem twoBand_slab_closed_cycle_windings (T : ℝ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) (n : ℕ) :
    let μ := twoBandSlabMeasure T L₁ L₂ L₃
    let P := twoBandSlabWindingExpansion true hA hφ hm q g hσ h₁ h₂ h₃
    let N := twoBandSlabWindingExpansion false hA hφ hm q g hσ h₁ h₂ h₃
    HasSum (fun w : SlabKernel.OddIndices TwoBandWinding n × TwoBandWinding => ∫ x, ∫ y,
        ((P.odd μ N n).term w.1).val x y * twoBandSlabWindingHop false A φ m q g σ L₁ L₂ L₃ w.2 y x ∂μ ∂μ)
      (twoBandSlabClosedCycle T hA hφ hm q g hσ h₁ h₂ h₃ n) := by
  intro μ P N
  exact P.closed_word μ N n

end UV.SectorPlane

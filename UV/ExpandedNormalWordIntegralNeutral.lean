import UV.ExpandedNormalWordIntegralShift

/-! The exact neutral Green block integral. Unlike the shifted block
model, its edge factors are `min(z,w)` and its vertex factors are the
literal radial Jacobian weights `(1+3*z)^(d-1)`.
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace UV.ExpandedNormalWord

variable {B E : Type*} [Fintype B] [Fintype E]

def neutralDepthKernel (d : B → ℝ) (src dst : E → B) (z : B → ℝ) : ℝ :=
  (∏ v, (1 + 3 * z v) ^ (d v - 1)) * ∏ e, min (z (src e)) (z (dst e))

def neutralUpperConstant (d : B → ℝ) : ℝ := ∏ v, (3 : ℝ) ^ |d v - 1|

def neutralLowerConstant (d : B → ℝ) : ℝ := ∏ v, (4 : ℝ) ^ (-|d v - 1|)

theorem neutralUpperConstant_pos (d : B → ℝ) : 0 < neutralUpperConstant d :=
  Finset.prod_pos fun _ _ => rpow_pos_of_pos (by norm_num) _

theorem neutralLowerConstant_pos (d : B → ℝ) : 0 < neutralLowerConstant d :=
  Finset.prod_pos fun _ _ => rpow_pos_of_pos (by norm_num) _

theorem rpow_uniform_comparison (C a A x : ℝ) (hA : 0 < A)
    (hlo : A ≤ x) (hhi : x ≤ C * A) :
    C ^ (-|a|) * A ^ a ≤ x ^ a ∧ x ^ a ≤ C ^ |a| * A ^ a := by
  have h1 : 1 ≤ x / A := (le_div_iff₀ hA).mpr (by simpa using hlo)
  have h2 : x / A ≤ C := (div_le_iff₀ hA).mpr hhi
  have hpos : 0 < x / A := zero_lt_one.trans_le h1
  have hfac : x ^ a = (x / A) ^ a * A ^ a := by
    rw [← mul_rpow hpos.le hA.le, div_mul_cancel₀ _ hA.ne']
  rw [hfac]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hA _).le
    exact (rpow_le_rpow_of_nonpos hpos h2 (neg_nonpos.mpr (abs_nonneg a))).trans
      (rpow_le_rpow_of_exponent_le h1 (neg_abs_le a))
  · apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hA _).le
    exact (rpow_le_rpow_of_exponent_le h1 (le_abs_self a)).trans
      (rpow_le_rpow hpos.le h2 (abs_nonneg a))

theorem measurable_neutralDepthKernel (d : B → ℝ) (src dst : E → B) :
    Measurable (neutralDepthKernel d src dst) := by
  unfold neutralDepthKernel
  fun_prop

theorem measurable_shiftedBlockKernel (d : B → ℝ) (src dst : E → B) :
    Measurable (shiftedBlockKernel d src dst) := by
  unfold shiftedBlockKernel
  fun_prop

theorem neutralDepthKernel_nonneg (d : B → ℝ) (src dst : E → B)
    {z : B → ℝ} (hz : z ∈ nonnegativeBlockDomain) :
    0 ≤ neutralDepthKernel d src dst z := by
  have hz0 (i) : 0 ≤ z i := hz i (mem_univ i)
  exact mul_nonneg (Finset.prod_nonneg fun i _ => rpow_nonneg (by linarith [hz0 i]) _)
    (Finset.prod_nonneg fun e _ => le_min (hz0 _) (hz0 _))

theorem shiftedBlockKernel_nonneg (d : B → ℝ) (src dst : E → B)
    {z : B → ℝ} (hz : z ∈ nonnegativeBlockDomain) :
    0 ≤ shiftedBlockKernel d src dst z := by
  have hz0 (i) : 0 ≤ z i := hz i (mem_univ i)
  exact mul_nonneg (Finset.prod_nonneg fun i _ => rpow_nonneg (by linarith [hz0 i]) _)
    (Finset.prod_nonneg fun e _ => le_min (by linarith [hz0 (src e)])
      (by linarith [hz0 (dst e)]))

/-- A uniform majorant on the full positive orthant. -/
theorem neutralDepthKernel_upper (d : B → ℝ) (src dst : E → B)
    {z : B → ℝ} (hz : z ∈ nonnegativeBlockDomain) :
    neutralDepthKernel d src dst z ≤
      neutralUpperConstant d * shiftedBlockKernel d src dst z := by
  have hz0 (i) : 0 ≤ z i := hz i (mem_univ i)
  have hw (i) : (1 + 3 * z i) ^ (d i - 1) ≤
      (3 : ℝ) ^ |d i - 1| * (1 + z i) ^ (d i - 1) :=
    (rpow_uniform_comparison 3 (d i - 1) (1 + z i) (1 + 3 * z i)
      (by linarith [hz0 i]) (by linarith [hz0 i]) (by linarith)).2
  calc
    _ ≤ (∏ i, (3 : ℝ) ^ |d i - 1| * (1 + z i) ^ (d i - 1)) *
        ∏ e, min (1 + z (src e)) (1 + z (dst e)) := by
      apply mul_le_mul
      · exact Finset.prod_le_prod (fun i _ => rpow_nonneg (by linarith [hz0 i]) _)
          (fun i _ => hw i)
      · exact Finset.prod_le_prod
          (fun e _ => le_min (hz0 _) (hz0 _))
          (fun e _ => min_le_min (by linarith) (by linarith))
      · exact Finset.prod_nonneg fun e _ => le_min (hz0 _) (hz0 _)
      · exact Finset.prod_nonneg fun i _ => mul_nonneg (rpow_nonneg (by norm_num) _)
          (rpow_nonneg (by linarith [hz0 i]) _)
    _ = _ := by simp only [Finset.prod_mul_distrib, neutralUpperConstant,
      shiftedBlockKernel, mul_assoc]

/-- On a translated orthant the exact neutral kernel also dominates
the shifted block kernel by a positive uniform constant. -/
theorem neutralDepthKernel_shift_lower (d : B → ℝ) (src dst : E → B)
    {z : B → ℝ} (hz : z ∈ nonnegativeBlockDomain) :
    neutralLowerConstant d * shiftedBlockKernel d src dst z ≤
      neutralDepthKernel d src dst (z + fun _ => 1) := by
  have hz0 (i) : 0 ≤ z i := hz i (mem_univ i)
  have hw (i) : (4 : ℝ) ^ (-|d i - 1|) * (1 + z i) ^ (d i - 1) ≤
      (1 + 3 * (z i + 1)) ^ (d i - 1) :=
    (rpow_uniform_comparison 4 (d i - 1) (1 + z i) (1 + 3 * (z i + 1))
      (by linarith [hz0 i]) (by linarith [hz0 i]) (by linarith [hz0 i])).1
  unfold neutralLowerConstant shiftedBlockKernel neutralDepthKernel
  simp only [Pi.add_apply]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  have he : (∏ e, min (1 + z (src e)) (1 + z (dst e))) =
      ∏ e, min (z (src e) + 1) (z (dst e) + 1) := by
    simp only [add_comm]
  rw [he]
  apply mul_le_mul_of_nonneg_right
  · exact Finset.prod_le_prod
      (fun i _ => mul_nonneg (rpow_nonneg (by norm_num) _)
        (rpow_nonneg (by linarith [hz0 i]) _)) (fun i _ => hw i)
  · exact Finset.prod_nonneg fun e _ => le_min (by linarith [hz0 (src e)])
      (by linarith [hz0 (dst e)])

theorem integrableOn_neutralDepthKernel_iff_shifted
    (d : B → ℝ) (src dst : E → B) :
    IntegrableOn (neutralDepthKernel d src dst) nonnegativeBlockDomain ↔
      IntegrableOn (shiftedBlockKernel d src dst) nonnegativeBlockDomain := by
  have hm : MeasurableSet (nonnegativeBlockDomain : Set (B → ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ici
  constructor
  · intro h
    have hdeep : IntegrableOn (neutralDepthKernel d src dst) blockDomain :=
      h.mono_set fun z hz i _ => le_trans (by norm_num : (0 : ℝ) ≤ 1)
        (mem_blockDomain.mp hz i)
    have he := measurePreserving_add_right (volume : Measure (B → ℝ)) (fun _ => 1)
    have hi := he.integrableOn_comp_preimage
      (Homeomorph.addRight (fun _ : B => (1 : ℝ))).measurableEmbedding
      (f := neutralDepthKernel d src dst) (s := blockDomain)
    rw [blockDomain_preimage_add_one] at hi
    have htranslated := hi.mpr hdeep
    have hsmall : IntegrableOn
        (fun z => neutralLowerConstant d * shiftedBlockKernel d src dst z)
        nonnegativeBlockDomain := by
      apply htranslated.mono'
        ((measurable_shiftedBlockKernel d src dst).const_mul _).aestronglyMeasurable
      filter_upwards [ae_restrict_mem hm] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (neutralLowerConstant_pos d).le (shiftedBlockKernel_nonneg d src dst hz))]
      exact neutralDepthKernel_shift_lower d src dst hz
    exact (integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (neutralLowerConstant_pos d).ne') _).mp hsmall
  · intro h
    apply (h.const_mul (neutralUpperConstant d)).mono'
      (measurable_neutralDepthKernel d src dst).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (neutralDepthKernel_nonneg d src dst hz)]
    exact neutralDepthKernel_upper d src dst hz

/-- Complete integrability criterion for the literal neutral Green
kernel with arbitrary vertex exponents, loops and repeated edges. -/
theorem integrableOn_neutralDepthKernel_iff_subset_cost_negative [DecidableEq B]
    (d : B → ℝ) (src dst : E → B) :
    IntegrableOn (neutralDepthKernel d src dst) nonnegativeBlockDomain ↔
      ∀ S : Finset B, S.Nonempty → subsetCost d src dst S < 0 := by
  rw [integrableOn_neutralDepthKernel_iff_shifted,
    integrableOn_shiftedBlockKernel_iff_subset_cost_negative]

def positiveBlockDomain : Set (B → ℝ) := Set.pi Set.univ fun _ => Ioi (0 : ℝ)

theorem restrict_positiveBlockDomain :
    (volume : Measure (B → ℝ)).restrict positiveBlockDomain =
      volume.restrict nonnegativeBlockDomain := by
  simp only [positiveBlockDomain, nonnegativeBlockDomain, volume_pi,
    Measure.restrict_pi_pi, restrict_Ioi_eq_restrict_Ici]

/-- The nonnegative integral criterion retains divergent values as
`∞`, on the actual open depth orthant. -/
theorem neutralDepthKernel_lintegral_ne_top_iff [DecidableEq B]
    (d : B → ℝ) (src dst : E → B) :
    (∫⁻ z in positiveBlockDomain, ENNReal.ofReal (neutralDepthKernel d src dst z)) ≠ ⊤ ↔
      ∀ S : Finset B, S.Nonempty → subsetCost d src dst S < 0 := by
  rw [restrict_positiveBlockDomain]
  rw [lintegral_ofReal_ne_top_iff_integrable
    (measurable_neutralDepthKernel d src dst).aestronglyMeasurable]
  · exact integrableOn_neutralDepthKernel_iff_subset_cost_negative d src dst
  · filter_upwards [ae_restrict_mem
      (MeasurableSet.univ_pi fun _ : B => measurableSet_Ici)] with z hz
    exact neutralDepthKernel_nonneg d src dst hz

end UV.ExpandedNormalWord

import UV.ChordFlatPhoton
import UV.AdvanceCurvatureWick

/-! Removing real mode blocks on the given product space. The
complement retains infinitely many modes. Independence holds for
any measurable function of the complement, including the uncut
ordinary determinant. -/

noncomputable section
open MeasureTheory Real Set ProbabilityTheory UV.SectorPlane UV.NextCurvatureLaw
open UV.ExtendCurvaturePotential UV.HeatLinkMaxwell UV.ResumeCurvatureRawBounds
open scoped Classical ENNReal
namespace UV.RelativeSoft.FlatPhoton

open private coords_independent from UV.AdvanceCurvatureWick

def mask (s : Set (ModeSlot 4)) (X : Sample) : Sample :=
  fun i => if i ∈ s then X i else 0

theorem mask_meas (s : Set (ModeSlot 4)) : Measurable (mask s) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ s
  · simpa only [mask,if_pos h] using (measurable_pi_apply i : Measurable (fun X : Sample => X i))
  · simp only [mask,if_neg h]
    exact measurable_const

theorem mask_comap {Ω : Type} [MeasurableSpace Ω] (f : Ω → Sample) (t : Set (ModeSlot 4))
    (h : ∀ i ∈ t, Measurable (fun x => f x i)) : Measurable (fun x => mask t (f x)) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ t
  · simpa only [mask,if_pos hi] using h i hi
  · simp only [mask,if_neg hi]
    exact measurable_const

theorem mask_independent (s : Set (ModeSlot 4)) :
    IndepFun (mask s) (mask sᶜ) (commonGaussian 4) := by
  let M := fun i : ModeSlot 4 => (inferInstance : MeasurableSpace ℝ).comap (fun X : Sample => X i)
  have hm (i) : M i ≤ (inferInstance : MeasurableSpace Sample) :=
    (measurable_pi_apply i).comap_le
  have hi : iIndep M (commonGaussian 4) := coords_independent 4
  have h (t : Set (ModeSlot 4)) : Measurable[⨆ i ∈ t, M i] (mask t) := by
    refine @mask_comap Sample (⨆ i ∈ t, M i) id t ?_
    intro i ht
    exact measurable_iff_comap_le.mpr (le_iSup₂_of_le i ht (le_refl (M i)))
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_iSup_of_disjoint hm hi disjoint_compl_right)
      (h s).comap_le) (h sᶜ).comap_le

variable (S : Finset MeanZeroMode)

def blocks : Set (ModeSlot 4) := {i | i.1 ∈ S}

def remove := mask (blocks S)ᶜ

theorem remove_meas : Measurable (remove S) := mask_meas _

theorem independent_average {g f : Sample → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hs : ∀ X, g (mask (blocks S) X) = g X) (hz : ∫ X, g X ∂commonGaussian 4 = 0) :
    ∫ X, g X * f (remove S X) ∂commonGaussian 4 = 0 := by
  have hi : IndepFun g (f ∘ remove S) (commonGaussian 4) := by
    rw [← show g ∘ mask (blocks S) = g from funext hs]
    exact (mask_independent (blocks S)).comp hg hf
  change (∫ X, g X * (f ∘ remove S) X ∂commonGaussian 4) = 0
  rw [hi.integral_fun_mul_eq_mul_integral hg.aestronglyMeasurable
    (hf.comp (remove_meas S)).aestronglyMeasurable,hz,zero_mul]

variable {X : Sample} (hx : X ∈ regularSet)

theorem remove_raw (X : Sample) (i : ModeSlot 4) :
    0 ≤ rawWeight (remove S X) i ∧ rawWeight (remove S X) i ≤ rawWeight X i := by
  have h := rawRegularization_nonneg i.1
  refine ⟨mul_nonneg h (abs_nonneg _),mul_le_mul_of_nonneg_left ?_ h⟩
  by_cases hi : i.1 ∈ S <;> simp [remove,mask,blocks,hi]

include hx

theorem remove_regular : sample (remove S X) = remove S X := by
  have hs : Summable (rawWeight X) := by simpa only [sample,if_pos hx] using sample_summable X
  have h := hs.of_nonneg_of_le (fun i => (remove_raw S X i).1) (fun i => (remove_raw S X i).2)
  exact if_pos (show remove S X ∈ regularSet from h.tsum_ofReal_ne_top.lt_top)

theorem remove_size : chordSize (remove S X) ≤ chordSize X := by
  have hs : Summable (rawWeight X) := by simpa only [sample,if_pos hx] using sample_summable X
  have h := hs.of_nonneg_of_le (fun i => (remove_raw S X i).1) (fun i => (remove_raw S X i).2)
  simp only [chordSize,remove_regular S hx,show sample X = X from if_pos hx]
  exact add_le_add le_rfl (h.tsum_le_tsum (fun i => (remove_raw S X i).2) hs)

theorem remove_read (D : ChordFrame) (a : ℝ) (u : UnitVector OSFourSpace) (k : MeanZeroMode) :
    read D a u (remove S X) k = if k ∈ S then 0 else read D a u X k := by
  simp only [read,remove_regular S hx,show sample X = X from if_pos hx]
  by_cases hk : k ∈ S <;> simp [raw,compressedGaussianPhoton,remove,mask,blocks,slot,hk]

end UV.RelativeSoft.FlatPhoton
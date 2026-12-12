import UV.LocalFinishPort

noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real

theorem sewing_correction (K S : ℝ → ℝ) {u v B : ℝ} (hu : 1≤u) (hv : u≤v)
    (hK : IntegrableOn K (Ioc 1 v)) (hs : IntegrableOn S (Ioi 1))
    (hl : B ≤ ∫ x in u..v, |K x|) :
    B - (∫ x in Ioi (1:ℝ), |S x|) ≤ ∫ x in (1:ℝ)..v, |S x-K x| := by
  rw [intervalIntegral.integral_of_le hv] at hl
  rw [intervalIntegral.integral_of_le (hu.trans hv)]
  have sub : Ioc 1 v ⊆ Ioi (1:ℝ) := Ioc_subset_Ioi_self
  have hi := hs.mono_set sub
  have h : B ≤ ∫ x in Ioc (1:ℝ) v, |K x| := hl.trans
    (setIntegral_mono_set hK.norm (.of_forall (fun x => abs_nonneg _))
      (Filter.Eventually.of_forall (fun _ hx => ⟨hu.trans_lt hx.1,hx.2⟩)))
  have hb : (∫ x in Ioc (1:ℝ) v, |S x|) ≤ ∫ x in Ioi (1:ℝ), |S x| :=
    setIntegral_mono_set hs.norm (.of_forall (fun x => abs_nonneg _))
      (.of_forall (fun _ hx => sub hx))
  have c : (∫ x in Ioc (1:ℝ) v, |K x|-|S x|) ≤
      ∫ x in Ioc (1:ℝ) v, |S x-K x| := by
    apply integral_mono (hK.norm.sub hi.norm) (hi.sub hK).norm
    intro x
    change |K x|-|S x|≤|S x-K x|
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  rw [integral_sub hK.abs hi.abs] at c
  exact (sub_le_sub h hb).trans c

theorem imaginary_coordinate (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0≤t) (hi : Integrable (fun x => cosh (2*x*t)) μ) :
    μ.real {x | (1:ℝ)/2 < |x|} * cosh t ≤ ∫ x, cosh (2*x*t) ∂μ := by
  have hm : MeasurableSet {x | (1:ℝ)/2 < |x|} := measurableSet_lt measurable_const measurable_id.abs
  rw [←smul_eq_mul,←setIntegral_const]
  apply le_trans _ (setIntegral_le_integral (s:={x | (1:ℝ)/2 < |x|}) hi (.of_forall (fun x => (cosh_pos _).le)))
  apply integral_mono_ae (integrable_const _) hi.integrableOn
  filter_upwards [ae_restrict_mem hm] with x hx
  change 1/2 < |x| at hx
  rw [cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg ht,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

end UV.LocalLaws

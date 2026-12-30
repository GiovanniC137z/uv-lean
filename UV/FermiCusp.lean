import UV.FermiCuspMoment

/-! The critical massless vacuum exists at every Wilson angle. Its
ordinary log has distinct finite one-sided derivatives at zero. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.Length

theorem modified_agrees {s θ : ℝ} (he : s*θ = |θ|) (h c : ℝ) :
    modifiedPartition h c s θ = fixedPartition h c θ := by
  simp only [modifiedPartition,extension_agrees he,fixedPartition]

theorem half_slope {h c s : ℝ} (hh : 0 < h) (hc : 0 < c) (hs : |s| = 1)
    {S : Set ℝ} (he : ∀ x ∈ S, s*x = |x|) :
    HasDerivWithinAt (fun x => log (fixedZ h c x)) (-(s/h)/2 * mean h c) S 0 := by
  let N := ∫ l in Ioi (0:ℝ), baseLaw h c l
  have hn : 0 < N := UV.SewnScalar.positive_integral (base_integrable hh hc) (by
    intro l hl; unfold baseLaw; positivity)
  have hp := fixedPartition_pos hh hc 0
  have e := modified_agrees (show s*0 = |(0:ℝ)| by simp) h c
  have hm : 0 < modifiedPartition h c s 0 / N := by rw [e]; exact div_pos hp hn
  have D := ((modified_deriv hh hc hs).div_const N).log hm.ne'
  have q : HasDerivAt (fun x => log (modifiedPartition h c s x / N))
      (-(s/h)/2 * mean h c) 0 := by
    convert D using 1
    rw [e,mean]
    field_simp
  apply q.hasDerivWithinAt.congr
  · intro x hx
    rw [modified_agrees (he x hx)]
    rfl
  rw [e]
  rfl

theorem massless_cusp {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    0 < mean h c ∧
    HasDerivWithinAt (fun x => log (fixedZ h c x)) (-(1/h)/2 * mean h c) (Ici 0) 0 ∧
    HasDerivWithinAt (fun x => log (fixedZ h c x)) ((1/h)/2 * mean h c) (Iic 0) 0 ∧
    ¬ DifferentiableAt ℝ (fun x => log (fixedZ h c x)) 0 := by
  have hr := half_slope hh hc abs_one (S:=Ici 0) (fun x hx => by rw [one_mul,abs_of_nonneg hx])
  have hl := half_slope hh hc (by norm_num : |(-1:ℝ)| = 1) (S:=Iic 0)
    (fun x hx => by rw [neg_one_mul,abs_of_nonpos hx])
  rw [neg_div h (1:ℝ),neg_neg] at hl
  have hp := mean_pos hh hc
  refine ⟨hp,hr,hl,?_⟩
  intro hd
  have d := hd.hasDerivAt
  have e := d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have f := d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
  rw [hr.derivWithin (uniqueDiffWithinAt_Ici 0)] at e
  rw [hl.derivWithin (uniqueDiffWithinAt_Iic 0)] at f
  rw [neg_div,neg_mul] at e
  linarith [show 0 < 1/h/2 * mean h c by positivity]

end UV.Length

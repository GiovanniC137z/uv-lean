import UV.HeatLinkWindingOverlap

/-! Exact cell integral for all diagonal and off-diagonal positive
period-lift envelopes. Winding differences range over the full lattice. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace UV.HeatLinkMarks

private theorem lift_cont (σ : ℝ) : Continuous (liftSize σ) := by unfold liftSize density wilsonHeatWindow; fun_prop

private theorem lift_nonneg {σ : ℝ} (hσ : 0<σ) (x : OSFourSpace) : 0≤liftSize σ x :=
  div_nonneg (mul_nonneg (norm_nonneg _) (density_pos hσ _).le) (sq_nonneg _)

private theorem overlap_forward {σ : ℝ} (hσ : 0<σ) (w : OSFourSpace) :
    (∫⁻ z : OSFourSpace, ENNReal.ofReal (liftSize σ z*liftSize σ (z+w))) = ENNReal.ofReal (pairOverlap σ w) := by
  let f := fun z => liftSize σ (z-(1/2:ℝ) • w)*liftSize σ (z+(1/2:ℝ) • w)
  have hshift (z : OSFourSpace) : f (z+(1/2:ℝ) • w) = liftSize σ z*liftSize σ (z+w) := by
    dsimp only [f]; rw [add_sub_cancel_right,add_assoc,←add_smul]; norm_num
  simp_rw [←hshift]
  rw [lintegral_add_right_eq_self (μ := (volume : Measure OSFourSpace)) (fun z => ENNReal.ofReal (f z))]
  exact (ofReal_integral_eq_lintegral_ofReal (distinct_lift_bound hσ w).1 (ae_of_all _ fun _ =>
    mul_nonneg (lift_nonneg hσ _) (lift_nonneg hσ _))).symm

/-- Unfolding by the first lift counts each ordered pair at its unique
difference. A set of differences can, in particular, omit the diagonal. -/
theorem period_lift_pairs (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) (D : Set (NormalReciprocalLattice b)) :
    (∫⁻ z in ZSpan.fundamentalDomain b, ∑' k : NormalReciprocalLattice b, ∑' l : NormalReciprocalLattice b,
      D.indicator (fun _ => ENNReal.ofReal (liftSize σ ((k:OSFourSpace)+z)*liftSize σ ((l:OSFourSpace)+z))) (l-k)) =
    ∑' w : NormalReciprocalLattice b, D.indicator (fun w : NormalReciprocalLattice b => ENNReal.ofReal (pairOverlap σ w)) w := by
  classical
  let L := NormalReciprocalLattice b
  let f := fun (w : L) (x : OSFourSpace) => D.indicator (fun _ => ENNReal.ofReal (liftSize σ x*liftSize σ (x+(w:OSFourSpace)))) w
  have hm (w : L) : Measurable (f w) := by
    by_cases hw : w∈D
    · simp only [f,indicator_of_mem hw]
      exact ((lift_cont σ).measurable.mul ((lift_cont σ).measurable.comp (measurable_id.add_const _))).ennreal_ofReal
    · simp only [f,indicator_of_notMem hw]; exact measurable_const
  have hinner (k : L) (z : OSFourSpace) :
      (∑' l : L, D.indicator (fun _ => ENNReal.ofReal (liftSize σ ((k:OSFourSpace)+z)*liftSize σ ((l:OSFourSpace)+z))) (l-k)) =
      ∑' w : L, f w ((k:OSFourSpace)+z) := by
    rw [←(Equiv.addRight k).tsum_eq (f := fun l : L => D.indicator (fun _ => ENNReal.ofReal
      (liftSize σ ((k:OSFourSpace)+z)*liftSize σ ((l:OSFourSpace)+z))) (l-k))]
    apply tsum_congr
    intro w
    rw [show (Equiv.addRight k) w=w+k from rfl,add_sub_cancel_right]
    dsimp only [f,Submodule.coe_add]
    rw [show (w:OSFourSpace)+k+z=k+z+w by abel]
  calc
    _ = ∫⁻ z in ZSpan.fundamentalDomain b, ∑' k : L, ∑' w : L, f w ((k:OSFourSpace)+z) := by
      apply lintegral_congr; intro z; exact tsum_congr (fun k => hinner k z)
    _ = _ := ?_
  have hper (w : L) : (∫⁻ z in ZSpan.fundamentalDomain b, ∑' k : L, f w ((k:OSFourSpace)+z)) = ∫⁻ x, f w x := by
    letI : MeasurableVAdd L OSFourSpace := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
    letI : VAddInvariantMeasure L OSFourSpace volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
    rw [lintegral_tsum (f := fun (k : L) (z : OSFourSpace) => f w ((k:OSFourSpace)+z))
      (fun k => ((hm w).comp (measurable_const.add measurable_id)).aemeasurable)]
    exact ((ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum'' (f w)).symm
  have hex (z : OSFourSpace) : (∑' k : L, ∑' w : L, f w ((k:OSFourSpace)+z)) =
      ∑' w : L, ∑' k : L, f w ((k:OSFourSpace)+z) := ENNReal.tsum_comm
  simp_rw [hex]
  rw [lintegral_tsum (f := fun (w : L) (z : OSFourSpace) => ∑' k : L, f w ((k:OSFourSpace)+z))
    (fun w => (Measurable.ennreal_tsum (fun k : L => (hm w).comp
    (measurable_const.add measurable_id))).aemeasurable)]
  apply tsum_congr
  intro w
  rw [hper]
  by_cases hw : w∈D
  · simp only [f,indicator_of_mem hw]; exact overlap_forward hσ w
  · simp [f,hw]

theorem cell_distinct_overlap (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ σ : ℝ, 0<σ → σ≤1 →
    (∫⁻ z in ZSpan.fundamentalDomain b, ∑' k : NormalReciprocalLattice b, ∑' l : NormalReciprocalLattice b,
      if l=k then 0 else ENNReal.ofReal (liftSize σ ((k:OSFourSpace)+z)*liftSize σ ((l:OSFourSpace)+z))) ≤
      ENNReal.ofReal (liftDiagonal σ*C*exp (-c/σ^2)) := by
  classical
  obtain ⟨C,c,hC,hc,H⟩ := total_distinct_lifts b
  refine ⟨C,c,hC,hc,fun σ hσ h1 => ?_⟩
  have h := period_lift_pairs b hσ ({0}ᶜ : Set (NormalReciprocalLattice b))
  simp only [indicator,mem_compl_iff,mem_singleton_iff,sub_eq_zero,ite_not] at h
  rw [h]
  obtain ⟨hi,hb⟩ := H σ hσ h1
  apply le_trans _ (ENNReal.ofReal_le_ofReal hb)
  rw [ENNReal.ofReal_tsum_of_nonneg _ hi]
  · apply le_of_eq; apply tsum_congr; intro w
    split <;> simp_all only [ENNReal.ofReal_zero]
  · intro w; split <;> simp [pairOverlap_nonneg hσ]

end UV.HeatLinkMarks

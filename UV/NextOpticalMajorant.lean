import UV.GlobalAssembly

/-! The closing interpretation of graphwise ultraviolet finiteness.
The majorant gives a uniform bound even on the outer integral of the
dominated tensor norm. No measurability of the dominated tensor is
required for that estimate. Measurability then gives Bochner integrability. -/

noncomputable section
namespace UV
open MeasureTheory Real Set
open scoped ENNReal

theorem global_uv_tensor
    {I P F G : Type*} [Fintype I] {L : ℕ}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    (Croute : Matrix I (Fin L) ℝ) (hrank : Croute.rank = L)
    (R : P → I → LoopMomentum) {B C D a : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 < a)
    (hR : ∀ p, ‖R p‖ ≤ B)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hcontrol : GapOrEndpoint ρ D)
    (E : I → ℝ → ℝ) (α0 K : I → ℝ)
    (hmE : ∀ i, Measurable (E i)) (hE : ∀ i, IntegrableOn (E i) (Ioi 0))
    (hpos : ∀ i α, 0 < α → 0 ≤ E i α)
    (hα0 : ∀ i, 0 < α0 i) (hK : ∀ i, ∀ α ∈ Ioc 0 (α0 i), E i α ≤ K i)
    (N : P → (Fin L → LoopMomentum) → F) (hmN : ∀ p, StronglyMeasurable (N p))
    (hN : ∀ p k, ‖N p k‖ ≤ C * (1 + ‖k‖ ^ D))
    (T : P → (Fin L → LoopMomentum) → G)
    (dom : ∀ p k, ‖T p k‖ ≤ ‖N p k‖ * ∏ i, schwingerLine ρ (E i) a
      (rectangularMomentum Croute R i p k)) :
    let μ := Measure.pi fun _ : Fin L => (volume : Measure LoopMomentum)
    (⨆ p, ∫⁻ k, ENNReal.ofReal (‖T p k‖/(2*π)^(4*L)) ∂μ) < ⊤ ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, AEStronglyMeasurable (T p) μ →
      Integrable (T p) μ ∧ (∫ k, ‖T p k‖/(2*π)^(4*L) ∂μ) ≤ A := by
  intro μ
  obtain ⟨A,hA,h⟩ := global_uv Croute hrank R hB hC hD ha hR ρ hneg hcontrol E α0 K
    hmE hE hpos hα0 hK N hmN hN
  let f := fun p k => (∏ i, schwingerLine ρ (E i) a
      (rectangularMomentum Croute R i p k)) • N p k
  have cmp (p k) : ‖T p k‖ ≤ ‖f p k‖ := by
    have hnn := Finset.prod_nonneg (s := Finset.univ) (fun i _ =>
      schwingerLine_nonneg ρ (hpos i) a (rectangularMomentum Croute R i p k))
    rw [show f p k = (∏ i, schwingerLine ρ (E i) a
      (rectangularMomentum Croute R i p k)) • N p k from rfl,norm_smul,Real.norm_of_nonneg hnn,mul_comm]
    exact dom p k
  constructor
  · refine lt_of_le_of_lt (iSup_le fun p => ?_) (ENNReal.ofReal_lt_top (r := A))
    have hi : Integrable (fun k => ‖f p k‖/(2*π)^(4*L)) μ := (h p).1.norm.div_const _
    apply le_trans _ (ENNReal.ofReal_le_ofReal (h p).2.1)
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by dsimp; positivity)]
    exact lintegral_mono fun k => ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (cmp p k) (by positivity))
  · refine ⟨A,hA,fun p hp => ?_⟩
    have ht : Integrable (T p) μ := (h p).1.mono hp (.of_forall (cmp p))
    refine ⟨ht,le_trans (integral_mono (ht.norm.div_const _)
      ((h p).1.norm.div_const _) ?_) (h p).2.1⟩
    exact fun k => div_le_div_of_nonneg_right (cmp p k) (by positivity)

end UV

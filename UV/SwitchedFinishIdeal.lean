import UV.SwitchedFinishDisplays

/-! Integrated ideal inequalities for the time kernel acting on spatial Hilbert–Schmidt fibres. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- X is the normed space of spatial Hilbert–Schmidt kernels, A is left hopping
and P is the free slot propagation, acting on the output fibre. -/
theorem two_sided_slot_ideal {μ : Measure ℝ} [SFinite μ]
    (A : ℝ → X →L[ℝ] X) (P : ℝ → ℝ → X →L[ℝ] X) (K : ℝ → X)
    (a : ℝ → ℝ) (ha : ∀ t, ‖A t‖ ≤ a t) (hp : ∀ t s, ‖P t s‖ ≤ 1)
    (ia : Integrable (fun t => a t ^ 2) μ) (ik : Integrable (fun s => ‖K s‖ ^ 2) μ)
    (hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => ‖A p.1 (P p.1 p.2 (K p.2))‖ ^ 2) (μ.prod μ)) :
    Integrable (fun p : ℝ × ℝ => ‖A p.1 (P p.1 p.2 (K p.2))‖ ^ 2) (μ.prod μ) ∧
    (∫ p, ‖A p.1 (P p.1 p.2 (K p.2))‖ ^ 2 ∂μ.prod μ) ≤
      (∫ t, a t ^ 2 ∂μ) * ∫ s, ‖K s‖ ^ 2 ∂μ := by
  have h : ∀ p : ℝ × ℝ, ‖A p.1 (P p.1 p.2 (K p.2))‖ ^ 2 ≤ a p.1 ^ 2 * ‖K p.2‖ ^ 2 := by
    rintro ⟨t,s⟩
    dsimp
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply ((A t).le_of_opNorm_le (ha t) _).trans
    exact mul_le_mul_of_nonneg_left
      (by simpa using (P t s).le_of_opNorm_le (hp t s) (K s))
      ((norm_nonneg _).trans (ha t))
  have hi := (ia.mul_prod ik).mono' hm (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h p)
  refine ⟨hi, ?_⟩
  rw [← integral_prod_mul]
  exact integral_mono hi (ia.mul_prod ik) h

/-- The output time is integrated over all ℝ (extend the propagator by zero
outside a finite window if necessary). The mass constant is independent of T. -/
theorem free_slot_ideal {μ : Measure ℝ} [SFinite μ]
    (P : ℝ → ℝ → X →L[ℝ] X) (K : ℝ → X)
    {m : ℝ} (hm : 0 < m)
    (hp : ∀ t s, ‖P t s‖ ≤ exp (-m * |t-s|))
    (ik : Integrable (fun s => ‖K s‖ ^ 2) μ)
    (hM : AEStronglyMeasurable
      (fun p : ℝ × ℝ => ‖P p.1 p.2 (K p.2)‖ ^ 2) (volume.prod μ)) :
    Integrable (fun p : ℝ × ℝ => ‖P p.1 p.2 (K p.2)‖ ^ 2) (volume.prod μ) ∧
    (∫ p, ‖P p.1 p.2 (K p.2)‖ ^ 2 ∂volume.prod μ) ≤
      (∫ x : ℝ, exp (-m * |x|)) * ∫ s, ‖K s‖ ^ 2 ∂μ := by
  let G := fun x : ℝ => exp (-m * |x|)
  have ig : Integrable G := by
    have l : IntegrableOn G (Iic 0) := by
      refine (integrableOn_exp_mul_Iic hm 0).congr_fun ?_ measurableSet_Iic
      intro x hx
      simp [G, abs_of_nonpos (show x ≤ 0 from hx)]
    have r : IntegrableOn G (Ioi 0) := by
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0).congr_fun ?_ measurableSet_Ioi
      intro x hx
      simp [G, abs_of_pos (show 0 < x from hx)]
    simpa using l.union r
  let φ := fun p : ℝ × ℝ => (p.2, -p.2 + p.1)
  let F := fun p : ℝ × ℝ => ‖K p.1‖ ^ 2 * G p.2
  have hφ : MeasurePreserving φ (volume.prod μ) (μ.prod volume) :=
    measurePreserving_prod_neg_add_swap volume μ
  have iF : Integrable F (μ.prod volume) := ik.mul_prod ig
  have h : ∀ p : ℝ × ℝ, ‖P p.1 p.2 (K p.2)‖ ^ 2 ≤ F (φ p) := by
    rintro ⟨t,s⟩
    change ‖P t s (K s)‖ ^ 2 ≤ ‖K s‖ ^ 2 * exp (-m * |-s+t|)
    rw [add_comm (-s), ← sub_eq_add_neg, mul_comm]
    apply (pow_le_pow_left₀ (norm_nonneg _) ((P t s).le_of_opNorm_le (hp t s) (K s)) 2).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sq]
    exact mul_le_of_le_one_left (exp_pos _).le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (abs_nonneg _)))
  have ii := hφ.integrable_comp_of_integrable iF
  have i := ii.mono' hM (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h p)
  refine ⟨i, (integral_mono i ii h).trans_eq ?_⟩
  change (∫ p, F (φ p) ∂volume.prod μ) = _
  rw [← integral_map hφ.measurable.aemeasurable
    (show AEStronglyMeasurable F ((volume.prod μ).map φ) by
      rw [hφ.map_eq]; exact iF.aestronglyMeasurable), hφ.map_eq]
  exact (integral_prod_mul (μ := μ) (ν := volume)
    (fun s => ‖K s‖ ^ 2) G).trans (mul_comm _ _)

end UV.ClosedReturn

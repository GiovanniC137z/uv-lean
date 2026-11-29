import UV.ContinueTwoBandGradedWords

/-! Absolute integration over the original carrier frequency and spatial
lattice in an arbitrary finite-slot word. The lattice shifts may differ at
every insertion, with the same onsite subtraction at the same loop momentum. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

omit [Nonempty ι] in
private theorem graded_product_continuous (A : ℕ → GradedHopping ι) {m : ℝ} (hm : 0<m)
    (r : ℝ) (b : ℕ → ℝ) (n : ℕ) : Continuous (fun s => gradedScalarProduct A m r b s n) := by
  induction n with
  | zero => exact continuous_const
  | succ j ih => exact ih.matrix_mul (((A j).scale r|>.resolvent_continuous hm).comp (continuous_id.add continuous_const))

/-- The scalar word uses the onsite-normalized difference before absolute
values. A summable norm for the shifted hopping symbol at each insertion gives
the explicit joint estimate, for every hopping amplitude. -/
theorem graded_relative_lattice_integral {m : ℝ} (hm : 0<m) (A : ℕ → κ → GradedHopping ι)
    (b : ℕ → ℝ) (n : ℕ) (hA : ∀ j ∈ range n, Integrable (fun k => ‖(A j k).hop‖) count) :
    let W := fun p : ℝ × κ => gradedRelativeTrace (fun j => A j p.2) m b n p.1
    Integrable W (volume.prod count) ∧ (∫ p, ‖W p‖ ∂volume.prod count) ≤
      (Fintype.card ι:ℝ)*(max 1 m⁻¹)^n*(Real.pi/m)*∑ j ∈ range n, ∫ k, ‖(A j k).hop‖ ∂count := by
  intro W
  let C := (Fintype.card ι:ℝ)*(max 1 m⁻¹)^n
  let F := fun (j : ℕ) (s : ℝ) => (twoBandFrequencyBound m (s+b j))^2
  let K := fun (j : ℕ) (p : ℝ × κ) => F j p.1 * ‖(A j p.2).hop‖
  have hI (j : ℕ) : Integrable (F j) := (measurePreserving_add_right (volume : Measure ℝ) (b j)).integrable_comp_of_integrable
    (twoBand_frequency_integral hm).1
  have hE (j : ℕ) : (∫ s, F j s)=Real.pi/m :=
    ((measurePreserving_add_right (volume : Measure ℝ) (b j)).integral_comp
      (Homeomorph.addRight _).measurableEmbedding _).trans (twoBand_frequency_integral hm).2
  have hK (j : ℕ) (hj : j ∈ range n) : Integrable (K j) (volume.prod count) := (hI j).mul_prod (hA j hj)
  have hM : Measurable W := measurable_from_prod_countable_left (fun k =>
    ((graded_product_continuous (fun j => A j k) hm 1 b n).sub
      (graded_product_continuous (fun j => A j k) hm 0 b n)).matrix_trace.measurable)
  have hle (p : ℝ × κ) : ‖W p‖ ≤ C*∑ j ∈ range n, K j p := graded_relative_trace_bound _ hm _ _ _
  have hdom := (integrable_finset_sum (range n) hK).const_mul C
  have hi := hdom.mono' hM.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hi,(integral_mono hi.norm hdom hle).trans_eq ?_⟩
  have hcell (j : ℕ) : (∫ p, K j p ∂volume.prod count) = (Real.pi/m)*∫ k, ‖(A j k).hop‖ ∂count := by
    rw [←hE j]
    exact integral_prod_mul (F j) (fun k : κ => ‖(A j k).hop‖)
  rw [integral_const_mul,integral_finset_sum _ hK]
  simp_rw [hcell]
  rw [←mul_sum]
  unfold C
  ring

def gradedMixedProduct (A : ℕ → GradedHopping ι) (V : ℕ → Matrix ι ι ℂ) (m : ℝ) (b : ℕ → ℝ) (s : ℝ) :
    ℕ → Matrix ι ι ℂ
  | 0 => 1
  | j+1 => gradedMixedProduct A V m b s j * ((A j).resolvent m (s+b j)*V j)

private theorem graded_mixed_freq_prod (A : ℕ → GradedHopping ι) (V : ℕ → Matrix ι ι ℂ)
    {m : ℝ} (hm : 0<m) (b : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    ‖gradedMixedProduct A V m b s N‖ ≤
      (∏ j ∈ range N, twoBandFrequencyBound m (s+b j)) * ∏ j ∈ range N, ‖V j‖ := by
  induction N with
  | zero => simp [gradedMixedProduct]
  | succ n ih =>
    have hM := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((A n).resolvent_bound hm (s+b n)) (norm_nonneg (V n)))
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul ih hM (norm_nonneg _) ((norm_nonneg _).trans ih)).trans_eq
    rw [prod_range_succ,prod_range_succ]
    ring

private theorem graded_freq_cap {m : ℝ} (hm : 0<m) (s : ℝ) (b : ℕ → ℝ) (r : ℕ) :
    (∏ j ∈ range (r+2), twoBandFrequencyBound m (s+b j)) ≤
      (m⁻¹)^r*(twoBandFrequencyBound m (s+b 0)*twoBandFrequencyBound m (s+b 1)) := by
  induction r with
  | zero => simp [prod_range_succ]
  | succ r ih =>
    rw [prod_range_succ,pow_succ]
    apply (mul_le_mul ih (twoBand_resolvent_bound hm 0 _).2 (by unfold twoBandFrequencyBound; positivity)
      (by unfold twoBandFrequencyBound; positivity)).trans_eq
    ring

/-- Mixed contact words of length two or more only need the product of
spatial vertex norms in lattice L¹. This condition follows from one spatial
mark in L¹ and bounded remaining contacts. -/
theorem graded_mixed_lattice_integral {m : ℝ} (hm : 0<m) (A : ℕ → κ → GradedHopping ι)
    (V : ℕ → κ → Matrix ι ι ℂ) (b : ℕ → ℝ) (r : ℕ)
    (hV : Integrable (fun k => ∏ j ∈ range (r+2), ‖V j k‖) count) :
    let W := fun p : ℝ × κ => (gradedMixedProduct (fun j => A j p.2) (fun j => V j p.2) m b p.1 (r+2)).trace
    Integrable W (volume.prod count) ∧ (∫ p, ‖W p‖ ∂volume.prod count) ≤
      (Fintype.card ι:ℝ)*(m⁻¹)^r*(Real.pi/m)*∫ k, ∏ j ∈ range (r+2), ‖V j k‖ ∂count := by
  intro W
  let F := fun s => twoBandFrequencyBound m (s+b 0)*twoBandFrequencyBound m (s+b 1)
  let G := fun k => ∏ j ∈ range (r+2), ‖V j k‖
  let C := (Fintype.card ι:ℝ)*(m⁻¹)^r
  have hM : Measurable W := by
    apply measurable_from_prod_countable_left
    intro k
    have hc (n : ℕ) : Continuous (fun s => gradedMixedProduct (fun j => A j k) (fun j => V j k) m b s n) := by
      induction n with
      | zero => exact continuous_const
      | succ j ih => exact ih.matrix_mul ((((A j k).resolvent_continuous hm).comp
          (continuous_id.add continuous_const)).matrix_mul continuous_const)
    exact (hc _).matrix_trace.measurable
  have hF := twoBand_frequency_product hm (b 0) (b 1)
  have hi := (hF.1.mul_prod hV).const_mul C
  have hle (p : ℝ × κ) : ‖W p‖ ≤ C*(F p.1*G p.2) := by
    have h := graded_mixed_freq_prod (fun j => A j p.2) (fun j => V j p.2) hm b p.1 (r+2)
    have hn : 0 ≤ G p.2 := prod_nonneg fun _ _ => norm_nonneg _
    apply (graded_slot_trace_norm _).trans
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (graded_freq_cap hm p.1 b r) hn)) (Nat.cast_nonneg _)).trans_eq ?_
    dsimp only [C,F,G]
    ring
  have hiW := hi.mono' hM.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hiW,(integral_mono hiW.norm hi hle).trans ?_⟩
  rw [integral_const_mul,integral_prod_mul F G]
  have hG : 0 ≤ ∫ k, G k ∂count := integral_nonneg (fun k => prod_nonneg fun _ _ => norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF.2 hG) (by unfold C; positivity)).trans_eq (mul_assoc _ _ _).symm

end UV.SectorPlane

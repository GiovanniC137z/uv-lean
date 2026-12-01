import UV.HeatLinkChargedMarks
import UV.ContinueNormalLatticePackets

/-! Uniform summation of charged loop anchors on the reciprocal
four-lattice, including the straight Wilson-link cube average. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

/-- Sharp powers of the width for every marked vertex, both before
summation and after spending one vertex on a loop momentum. The shift
may depend on the entire set of fixed photon momenta. -/
theorem mark_sampling (b : NormalReciprocalBasis) (n : ℕ) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∀ σ : ℝ, 0<σ →
    ∀ (u : Fin (n+1) → UnitVector OSFourSpace) (s : OSFourSpace),
      let f := fun k => mark σ u (k+s)
      (∀ k, ‖f k‖ ≤ C*σ^n) ∧ Integrable f (normalLatticeMeasure b) ∧
        (∫ k, ‖f k‖ ∂normalLatticeMeasure b) ≤ D*σ^n*((min σ 1)^4)⁻¹ := by
  obtain ⟨C,hC,h⟩ := marked_decay n 6
  obtain ⟨B,hB,hb⟩ := normal_lattice_scaled_packet_shifts b
  refine ⟨C,C*B,hC,mul_nonneg hC hB,fun σ hσ u s => ?_⟩
  let F := fun k => mark σ u (k+s)
  let width := min σ 1
  have hw : 0<width := lt_min hσ zero_lt_one
  let K := fun k => normalPacketWeight (width • (k+s))
  have hCs := mul_nonneg hC (pow_nonneg hσ.le n)
  have hpt (k) : ‖F k‖ ≤ C*σ^n*K k := by
    dsimp only [K,normalPacketWeight]
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    apply le_trans _ (h σ hσ u (k+s))
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hw.le,Real.norm_of_nonneg hσ.le]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (min_le_left σ 1) (norm_nonneg (k+s))) 1
  have hK := hb width hw (min_le_right ..) s
  have hmajor := hK.1.const_mul (C*σ^n)
  have hi : Integrable F (normalLatticeMeasure b) := hmajor.mono'
    ((mark_continuous σ u).measurable.comp (measurable_id.add_const s)).aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨fun k => (hpt k).trans (mul_le_of_le_one_right hCs ?_),hi,?_⟩
  · apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  · apply (integral_mono hi.norm hmajor hpt).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hK.2 hCs).trans_eq (by ring)

def contactAverage {S : Type*} [MeasurableSpace S] (ν : Measure S) (σ : ℝ)
    {n : ℕ} (u : Fin n → UnitVector OSFourSpace) (shift : S → OSFourSpace) (k : OSFourSpace) :=
  ∫ t, mark σ u (k+shift t) ∂ν

/-- A probability average of translated marked kernels inherits any
uniform pointwise and integrated bounds on its translated sections. -/
theorem contact_average_bounds {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (μ : Measure OSFourSpace) [SFinite μ] {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector OSFourSpace)
    (shift : S → OSFourSpace) (hShift : Measurable shift) (B K : ℝ)
    (hsection : ∀ t, (∀ k, ‖mark σ u (k+shift t)‖≤B) ∧ Integrable (fun k => mark σ u (k+shift t)) μ ∧
      (∫ k, ‖mark σ u (k+shift t)‖ ∂μ) ≤ K) :
    let F := contactAverage ν σ u shift
    Measurable F ∧ (∀ k, ‖F k‖≤B) ∧ Integrable F μ ∧ (∫ k, ‖F k‖ ∂μ)≤K := by
  let f := fun z : OSFourSpace × S => mark σ u (z.1+shift z.2)
  have hf : Measurable f := (mark_continuous σ u).measurable.comp (measurable_fst.add (hShift.comp measurable_snd))
  have hN : Integrable (fun t => ∫ k, ‖f (k,t)‖ ∂μ) ν := by
    apply (integrable_const K).mono' (hf.aestronglyMeasurable.prod_swap.norm.integral_prod_right')
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hsection t).2.2
  have hi : Integrable f (μ.prod ν) :=
    (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => (hsection t).2.1,hN⟩
  refine ⟨hf.stronglyMeasurable.integral_prod_right'.measurable,fun k => ?_,hi.integral_prod_left,?_⟩
  · simpa [Measure.real_def] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun t => f (k,t)) (ae_of_all _ fun t => (hsection t).1 k)
  · change (∫ k, ‖∫ t, f (k,t) ∂ν‖ ∂μ) ≤ K
    calc
      _ ≤ ∫ k, (∫ t, ‖f (k,t)‖ ∂ν) ∂μ :=
        integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
          (fun k => norm_integral_le_integral_norm _)
      _ = ∫ t, (∫ k, ‖f (k,t)‖ ∂μ) ∂ν := integral_integral_swap hi.norm
      _ ≤ ∫ _ : S, K ∂ν := integral_mono hN (integrable_const K) (fun t => (hsection t).2.2)
      _ = K := by simp

/-- Sampling commutes with probability averaging at a contact. This
covers any number of coincident photon endpoints. -/
theorem contact_sampling (b : NormalReciprocalBasis) (n : ℕ) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∀ σ : ℝ, 0<σ →
    ∀ (u : Fin (n+1) → UnitVector OSFourSpace) {S : Type*} [MeasurableSpace S]
      (ν : Measure S) [IsProbabilityMeasure ν] (shift : S → OSFourSpace), Measurable shift →
      let F := contactAverage ν σ u shift
      Measurable F ∧ (∀ k, ‖F k‖ ≤ C*σ^n) ∧ Integrable F (normalLatticeMeasure b) ∧
        (∫ k, ‖F k‖ ∂normalLatticeMeasure b) ≤ D*σ^n*((min σ 1)^4)⁻¹ := by
  obtain ⟨C,D,hC,hD,H⟩ := mark_sampling b n
  refine ⟨C,D,hC,hD,?_⟩
  intro σ hσ u S _ ν _ shift hShift
  exact contact_average_bounds ν _ σ u shift hShift _ _ (fun t => H σ hσ u (shift t))

def chordShift {n : ℕ} (s : OSFourSpace) (p : Fin n → OSFourSpace) (t : Fin n → ℝ) :=
  s + ∑ i, t i • p i

theorem chordShift_measurable {n : ℕ} (s : OSFourSpace) (p : Fin n → OSFourSpace) :
    Measurable (chordShift s p) := by unfold chordShift; fun_prop

end UV.HeatLinkMarks

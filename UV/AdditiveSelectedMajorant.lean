import UV.SchwingerEnvelope

/-! The literal additive selected-coordinate majorant in
`eq:real-parameter-majorant`, including its integrability and real-data
continuity consequence. -/
noncomputable section
open MeasureTheory Set Real
open scoped BigOperators

namespace UV

theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hsum := Finset.sum_nonneg hs
    have hp := ih hs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 + f a by linarith),
      mul_nonneg hfa hsum]

theorem real_add_rpow_coarse {x y D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : 0 ≤ D) :
    (x + y) ^ D ≤ (2 : ℝ) ^ D * (x ^ D + y ^ D) := by
  have hmax : x + y ≤ 2 * max x y := by
    have := le_max_left x y
    have := le_max_right x y
    linarith
  calc
    _ ≤ (2 * max x y) ^ D := Real.rpow_le_rpow (add_nonneg hx hy) hmax hD
    _ = (2 : ℝ) ^ D * (max x y) ^ D := Real.mul_rpow (by norm_num) (hx.trans (le_max_left _ _))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_max hx hy hD]
      exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg hy D))
        (le_add_of_nonneg_left (Real.rpow_nonneg hx D))

theorem pi_norm_rpow_le_sum {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] (x : ι → E) {D : ℝ} :
    ‖x‖ ^ D ≤ ∑ i, ‖x i‖ ^ D := by
  obtain ⟨i, _, hi⟩ := Finset.sup_mem_of_nonempty (f := fun i => ‖x i‖₊)
    (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
  have he : ‖x‖ = ‖x i‖ := by
    rw [Pi.norm_def, ← hi]
    rfl
  rw [he]
  exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)

def selectedRoutingAdditiveConstant {ι : Type*} [Fintype ι]
    (e : (ι → LoopMomentum) ≃L[ℝ] (ι → LoopMomentum)) (B D : ℝ) : ℝ :=
  1 + ‖e.symm.toContinuousLinearMap‖ ^ D * (2 : ℝ) ^ D * (1 + B ^ D)

/-- Polynomial growth in the original loop norm yields the actual additive
coordinate envelope after any fixed invertible routing and bounded shift. -/
theorem selected_routing_additive_numerator_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : (ι → LoopMomentum) ≃L[ℝ] (ι → LoopMomentum))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (b ℓ : ι → LoopMomentum) (hb : ‖b‖ ≤ B) :
    1 + ‖e.symm (ℓ - b)‖ ^ D ≤
      selectedRoutingAdditiveConstant e B D * (1 + ∑ i, ‖ℓ i‖ ^ D) := by
  have hnorm : ‖e.symm (ℓ - b)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖ℓ‖ + B) :=
    (e.symm.toContinuousLinearMap.le_opNorm (ℓ - b)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hb _)) (norm_nonneg _))
  have hp := Real.rpow_le_rpow (norm_nonneg _) hnorm hD
  rw [Real.mul_rpow (norm_nonneg _) (by positivity)] at hp
  have hsum := pi_norm_rpow_le_sum ℓ (D := D)
  have hadd := real_add_rpow_coarse (norm_nonneg ℓ) hB hD
  have hbound := mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg (norm_nonneg e.symm.toContinuousLinearMap) D)
  have hs0 : 0 ≤ ∑ i, ‖ℓ i‖ ^ D := Finset.sum_nonneg fun _ _ => by positivity
  have he0 : 0 ≤ ‖e.symm.toContinuousLinearMap‖ ^ D * (2 : ℝ) ^ D := by positivity
  have hB0 : 0 ≤ B ^ D := Real.rpow_nonneg hB D
  unfold selectedRoutingAdditiveConstant
  nlinarith [mul_le_mul_of_nonneg_left hsum he0, mul_nonneg he0 (mul_nonneg hB0 hs0)]

def additiveSchwingerMajorant {ι : Type*} [Fintype ι]
    (ρ : ι → Measure ℝ) (E : ι → ℝ → ℝ) (a : ι → ℝ) (C D : ℝ)
    (ℓ : ι → LoopMomentum) : ℝ :=
  C * (1 + ∑ j, ‖ℓ j‖ ^ D) *
    ∏ j, laplace (ρ j) ((a j) ^ 2 * ‖ℓ j‖ ^ 2) * schwingerCovariance (E j) (‖ℓ j‖ ^ 2)

/-- Integrability of the literal one-plus-sum envelope, derived from the
source individual endpoint moments and infrared envelopes. -/
theorem additiveSchwingerMajorant_integrable {ι : Type*} [Fintype ι]
    (ρ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ρ i)]
    (hneg : ∀ i, ρ i (Iio 0) = 0) (hzero : ∀ i, ρ i {0} = 0)
    (E : ι → ℝ → ℝ) (a α0 K : ι → ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : ∀ i, 0 < a i)
    (hmE : ∀ i, Measurable (E i)) (hE : ∀ i, IntegrableOn (E i) (Ioi 0))
    (hpos : ∀ i α, 0 < α → 0 ≤ E i α)
    (hα0 : ∀ i, 0 < α0 i) (hK : ∀ i, ∀ α ∈ Ioc 0 (α0 i), E i α ≤ K i)
    (hM : ∀ i, inverseMoment (ρ i) (1 + D / 2) < ⊤) :
    Integrable (additiveSchwingerMajorant ρ E a C D) (Measure.pi fun _ : ι => volume) := by
  have hp := Integrable.fintype_prod fun i =>
    schwingerWeight_integrable (ρ i) (hneg i) (hzero i) (hmE i) (hE i) (hpos i)
      (hα0 i) (hK i) (ha i) hD le_rfl (hM i)
  have hline (i : ι) : Measurable (fun q : LoopMomentum =>
      laplace (ρ i) ((a i) ^ 2 * ‖q‖ ^ 2) * schwingerCovariance (E i) (‖q‖ ^ 2)) :=
    (schwinger_full_laplace_measurable (ρ i) (hneg i) (hzero i) (a i)).mul
      ((schwinger_covariance_measurable (hmE i)).comp (by fun_prop))
  have hm : Measurable (additiveSchwingerMajorant ρ E a C D) := by
    unfold additiveSchwingerMajorant
    apply Measurable.mul
    · fun_prop
    · exact Finset.measurable_prod _ fun i _ => (hline i).comp (measurable_pi_apply i)
  apply (hp.const_mul C).mono' hm.aestronglyMeasurable
  filter_upwards with ℓ
  have hline0 (j : ι) : 0 ≤ laplace (ρ j) ((a j) ^ 2 * ‖ℓ j‖ ^ 2) *
      schwingerCovariance (E j) (‖ℓ j‖ ^ 2) :=
    mul_nonneg (schwinger_full_laplace_nonneg _ _) (schwinger_covariance_nonneg (hpos j) _)
  have hs := one_add_sum_le_prod_one_add Finset.univ (fun j => ‖ℓ j‖ ^ D)
    (fun _ _ => by positivity)
  unfold additiveSchwingerMajorant
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC (by positivity))
    (Finset.prod_nonneg fun j _ => hline0 j))]
  calc
    _ ≤ C * (∏ j, (1 + ‖ℓ j‖ ^ D)) *
        ∏ j, laplace (ρ j) ((a j) ^ 2 * ‖ℓ j‖ ^ 2) * schwingerCovariance (E j) (‖ℓ j‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC)
        (Finset.prod_nonneg fun j _ => hline0 j)
    _ = _ := by
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      unfold schwingerWeight
      ring

/-- Dominated real external limits using the actual additive majorant. The
source's a.e. continuity is an explicit input and its domination follows from
this exact envelope. -/
theorem additiveSchwingerMajorant_continuous_integral
    {ι P F : Type*} [Fintype ι] [TopologicalSpace P] [FirstCountableTopology P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ρ i)]
    (hneg : ∀ i, ρ i (Iio 0) = 0) (hzero : ∀ i, ρ i {0} = 0)
    (E : ι → ℝ → ℝ) (a α0 K : ι → ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : ∀ i, 0 < a i)
    (hmE : ∀ i, Measurable (E i)) (hE : ∀ i, IntegrableOn (E i) (Ioi 0))
    (hpos : ∀ i α, 0 < α → 0 ≤ E i α)
    (hα0 : ∀ i, 0 < α0 i) (hK : ∀ i, ∀ α ∈ Ioc 0 (α0 i), E i α ≤ K i)
    (hM : ∀ i, inverseMoment (ρ i) (1 + D / 2) < ⊤)
    (f : P → (ι → LoopMomentum) → F)
    (hfm : ∀ p, AEStronglyMeasurable (f p) (Measure.pi fun _ : ι => volume))
    (hfbound : ∀ p ℓ, ‖f p ℓ‖ ≤ additiveSchwingerMajorant ρ E a C D ℓ)
    (hfcont : ∀ᵐ ℓ ∂(Measure.pi fun _ : ι => volume), Continuous fun p => f p ℓ) :
    Continuous (fun p => ∫ ℓ, f p ℓ ∂(Measure.pi fun _ : ι => volume)) := by
  exact continuous_of_dominated hfm (fun p => Filter.Eventually.of_forall (hfbound p))
    (additiveSchwingerMajorant_integrable ρ hneg hzero E a α0 K hC hD ha hmE hE hpos hα0 hK hM)
    hfcont

/-- The complete transformed graph is dominated by the literal additive
majorant: the source polynomial numerator and bounded unselected product are
used before integration, rather than postulating the desired graph bound. -/
theorem additiveSchwingerMajorant_complete_integrand_bound
    {ι P F : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ι → Measure ℝ) (E : ι → ℝ → ℝ) (a : ι → ℝ)
    (hpos : ∀ i α, 0 < α → 0 ≤ E i α)
    (e : (ι → LoopMomentum) ≃L[ℝ] (ι → LoopMomentum))
    (b : P → (ι → LoopMomentum)) (N : P → (ι → LoopMomentum) → F)
    (U : P → (ι → LoopMomentum) → ℝ) {CN H B D : ℝ}
    (hCN : 0 ≤ CN) (hH : 0 ≤ H) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ p, ‖b p‖ ≤ B)
    (hN : ∀ p k, ‖N p k‖ ≤ CN * (1 + ‖k‖ ^ D))
    (hU : ∀ p ℓ, |U p ℓ| ≤ H) (p : P) (ℓ : ι → LoopMomentum) :
    ‖((∏ j, laplace (ρ j) ((a j) ^ 2 * ‖ℓ j‖ ^ 2) *
        schwingerCovariance (E j) (‖ℓ j‖ ^ 2)) * U p ℓ) •
        N p (e.symm (ℓ - b p))‖ ≤
      additiveSchwingerMajorant ρ E a
        (CN * H * selectedRoutingAdditiveConstant e B D) D ℓ := by
  have hprod : 0 ≤ ∏ j, laplace (ρ j) ((a j) ^ 2 * ‖ℓ j‖ ^ 2) *
      schwingerCovariance (E j) (‖ℓ j‖ ^ 2) := by
    apply Finset.prod_nonneg
    intro j _
    exact mul_nonneg (schwinger_full_laplace_nonneg _ _)
      (schwinger_covariance_nonneg (hpos j) _)
  rw [norm_smul, norm_mul, Real.norm_of_nonneg hprod, Real.norm_eq_abs]
  have hn := selected_routing_additive_numerator_bound e hB hD (b p) ℓ (hb p)
  calc
    _ ≤ (∏ j, laplace (ρ j) ((a j) ^ 2 * ‖ℓ j‖ ^ 2) *
        schwingerCovariance (E j) (‖ℓ j‖ ^ 2)) * H *
        (CN * (1 + ‖e.symm (ℓ - b p)‖ ^ D)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hU p ℓ) hprod) (hN p _)
        (norm_nonneg _) (mul_nonneg hprod hH)
    _ ≤ (∏ j, laplace (ρ j) ((a j) ^ 2 * ‖ℓ j‖ ^ 2) *
        schwingerCovariance (E j) (‖ℓ j‖ ^ 2)) * H *
        (CN * (selectedRoutingAdditiveConstant e B D * (1 + ∑ j, ‖ℓ j‖ ^ D))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hCN) (mul_nonneg hprod hH)
    _ = _ := by unfold additiveSchwingerMajorant; ring

end UV

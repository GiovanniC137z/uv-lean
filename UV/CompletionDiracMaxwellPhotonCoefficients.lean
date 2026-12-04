import UV.CompletionDiracMaxwellPhotonAverage
import UV.CompletionDiracMaxwellGraphLimits
import UV.CompletionDiracMaxwellClosedCoefficients
import Lean.Util.CollectAxioms

/-! Closed Taylor coefficients with arbitrary fixed external photon modes.

The external product is inserted before the determinant is expanded or
the Gaussian integral is taken. Thus every coefficient contains one Wick
list on the union of its charged interaction positions and its external
photon positions. The charged ordering factor is still exactly 1/n!:
the pointwise principal-minor ordering identity is multiplied by the
same external observable before integration. External positions do not
contribute an extra coupling power or an extra factorial.

The same finite polynomial is identified both with the actual cutoff
expectation and with the physical joint Wick sum. Absolute momentum
convergence and the independently established Taylor cutoff limit then
identify the unrestricted graph coefficient with the actual derivative.
-/

noncomputable section
open MeasureTheory Matrix Filter Polynomial
open UV.MarkedRoot.OrderedAction
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

variable {β : Type*} [Fintype β]

theorem maxwell_marked_vertex_wick_scale {α : Type*} [Fintype α]
    (p : α → MaxwellMomentum) (c : α → Fin 4 → ℂ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (z : ℂ) :
    maxwellMarkedVertexWick p (fun i μ => z * c i μ) ep em =
      z ^ Fintype.card α * maxwellMarkedVertexWick p c ep em := by
  classical
  simp only [maxwellMarkedVertexWick, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.mul_sum, mul_assoc]

def maxwellMarkedLinearDetWick {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) : ℂ :=
  ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    maxwellMarkedVertexWick (fun i => p (σ i) i) (fun i => c (σ i) i) ep em

/-- Determinant alternation and the complete joint photon Wick word are
both retained in this finite matrix identity. -/
theorem maxwell_marked_linear_determinant_wick {α : Type*}
    [Fintype α] [DecidableEq α]
    (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Integrable (fun ω => (maxwellFiniteLinearMatrix p c ω).det *
      maxwellPhotonWord ep em ω) maxwellGaussianMeasure ∧
    (∫ ω, (maxwellFiniteLinearMatrix p c ω).det * maxwellPhotonWord ep em ω
      ∂maxwellGaussianMeasure) = maxwellMarkedLinearDetWick p c ep em := by
  classical
  let f := fun (σ : Equiv.Perm α) (ω : MaxwellGaussianSample) =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ i, maxwellFiniteVertex (fun j => p (σ j) j) (fun j => c (σ j) j) ω i) *
        maxwellPhotonWord ep em ω)
  have hw (σ : Equiv.Perm α) :=
    maxwell_marked_vertex_product_wick (fun i => p (σ i) i) (fun i => c (σ i) i) ep em
  have hi (σ : Equiv.Perm α) : Integrable (f σ) maxwellGaussianMeasure :=
    (hw σ).1.const_mul _
  have he : (fun ω => (maxwellFiniteLinearMatrix p c ω).det * maxwellPhotonWord ep em ω) =
      fun ω => ∑ σ : Equiv.Perm α, f σ ω := by
    funext ω
    rw [Matrix.det_apply', Finset.sum_mul]
    simp only [f, maxwellFiniteLinearMatrix, maxwellFiniteVertex, mul_assoc]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun σ _ => hi σ), ?_⟩
  rw [integral_finset_sum _ (fun σ _ => hi σ)]
  exact Finset.sum_congr rfl fun σ _ =>
    (integral_const_mul _ _).trans (congrArg (_ * ·) (hw σ).2)

theorem maxwell_marked_linear_wick_scale {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (z : ℂ) :
    maxwellMarkedLinearDetWick p (fun i j μ => z * c i j μ) ep em =
      z ^ Fintype.card α * maxwellMarkedLinearDetWick p c ep em := by
  classical
  simp only [maxwellMarkedLinearDetWick, maxwell_marked_vertex_wick_scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- Multiplication by the same external observable preserves the
proved charged ordering multiplicity, including repeated charged labels. -/
theorem maxwell_marked_linear_minor_wick_ordered {α : Type*}
    [Fintype α] [DecidableEq α]
    (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    (∑ t : Finset α, if t.card = n then
      maxwellMarkedLinearDetWick (fun i j : t => p i j) (fun i j : t => c i j) ep em
      else 0) =
      (n.factorial : ℂ)⁻¹ * ∑ q : Fin n → α,
        maxwellMarkedLinearDetWick (fun i j => p (q i) (q j))
          (fun i j => c (q i) (q j)) ep em := by
  classical
  let F := fun (t : Finset α) (ω : MaxwellGaussianSample) =>
    if t.card = n then
      (maxwellFiniteLinearMatrix (fun i j : t => p i j)
        (fun i j : t => c i j) ω).det * maxwellPhotonWord ep em ω else 0
  let G := fun (q : Fin n → α) (ω : MaxwellGaussianSample) =>
    (maxwellFiniteLinearMatrix (fun i j => p (q i) (q j))
      (fun i j => c (q i) (q j)) ω).det * maxwellPhotonWord ep em ω
  have ht (t : Finset α) := maxwell_marked_linear_determinant_wick
    (fun i j : t => p i j) (fun i j : t => c i j) ep em
  have hq (q : Fin n → α) := maxwell_marked_linear_determinant_wick
    (fun i j => p (q i) (q j)) (fun i j => c (q i) (q j)) ep em
  have hF (t : Finset α) : Integrable (F t) maxwellGaussianMeasure := by
    by_cases h : t.card = n
    · simpa only [F, if_pos h] using (ht t).1
    · simpa only [F, if_neg h] using
        (integrable_zero _ _ _ : Integrable (fun _ : MaxwellGaussianSample => (0 : ℂ))
          maxwellGaussianMeasure)
  have hFe (t : Finset α) : (∫ ω, F t ω ∂maxwellGaussianMeasure) =
      if t.card = n then
        maxwellMarkedLinearDetWick (fun i j : t => p i j) (fun i j : t => c i j) ep em
      else 0 := by
    by_cases h : t.card = n
    · simpa only [F, if_pos h] using (ht t).2
    · simp only [F, if_neg h, integral_zero]
  have he : (fun ω => ∑ t : Finset α, F t ω) =
      fun ω => (n.factorial : ℂ)⁻¹ * ∑ q : Fin n → α, G q ω := by
    funext ω
    simpa only [F, G, Finset.sum_mul, ite_mul, zero_mul, mul_assoc] using
      congrArg (fun x : ℂ => x * maxwellPhotonWord ep em ω)
        (UV.DeterminantOrderings.principal_minor_sum_eq_ordered_tuples
          (maxwellFiniteLinearMatrix p c ω) n)
  calc
    _ = ∫ ω, ∑ t : Finset α, F t ω ∂maxwellGaussianMeasure := by
      rw [integral_finset_sum _ (fun t _ => hF t)]
      exact Finset.sum_congr rfl fun t _ => (hFe t).symm
    _ = ∫ ω, (n.factorial : ℂ)⁻¹ * ∑ q : Fin n → α, G q ω
        ∂maxwellGaussianMeasure := congrArg (fun f => ∫ ω, f ω ∂maxwellGaussianMeasure) he
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum _ (fun q _ => (hq q).1)]
      congr 1
      exact Finset.sum_congr rfl fun q _ => (hq q).2

theorem maxwell_marked_finite_det_principal_minors {α : Type*}
    [Fintype α] [DecidableEq α] [DecidableEq β]
    (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    maxwellMarkedFiniteDetWick (1 : Matrix α α ℂ) p c ep em =
      ∑ t : Finset α, maxwellMarkedLinearDetWick
        (fun i j : t => p i j) (fun i j : t => c i j) ep em := by
  classical
  have ht (t : Finset α) := maxwell_marked_linear_determinant_wick
    (fun i j : t => p i j) (fun i j : t => c i j) ep em
  have he : (fun ω => (maxwellFiniteAffineMatrix (1 : Matrix α α ℂ) p c ω).det *
      maxwellPhotonWord ep em ω) = fun ω => ∑ t : Finset α,
      (maxwellFiniteLinearMatrix (fun i j : t => p i j) (fun i j : t => c i j) ω).det *
        maxwellPhotonWord ep em ω := by
    funext ω
    change (1 + maxwellFiniteLinearMatrix p c ω).det * maxwellPhotonWord ep em ω = _
    rw [SectorPlane.schur_det_principal_minors, Finset.sum_mul]
    rfl
  calc
    _ = ∫ ω, (maxwellFiniteAffineMatrix (1 : Matrix α α ℂ) p c ω).det *
        maxwellPhotonWord ep em ω ∂maxwellGaussianMeasure :=
      (maxwell_marked_affine_determinant_wick (1 : Matrix α α ℂ) p c ep em).2.symm
    _ = _ := by
      rw [he, integral_finset_sum _ (fun t _ => (ht t).1)]
      exact Finset.sum_congr rfl fun t _ => (ht t).2

def maxwellDiracPhotonFiniteGraphPolynomial (m L : ℝ)
    (s : Finset (MaxwellMomentum × Fin 4))
    (ep : β → MaxwellMomentum) (em : β → Fin 4) : ℂ[X] :=
  ∑ t : Finset s, Polynomial.monomial t.card
    (Complex.I ^ t.card * maxwellMarkedLinearDetWick
      (fun i j : t => i.val.val.1 - j.val.val.1)
      (fun i j : t => maxwellDiracVertexCoefficient m L i.val j.val) ep em)

theorem maxwell_dirac_photon_finite_polynomial_eval [DecidableEq β]
    (m L : ℝ) (s : Finset (MaxwellMomentum × Fin 4))
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (z : ℂ) :
    (maxwellDiracPhotonFiniteGraphPolynomial m L s ep em).eval z =
      maxwellDiracMarkedFiniteGraphSum m L s z ep em := by
  classical
  rw [maxwellDiracMarkedFiniteGraphSum, maxwell_marked_finite_det_principal_minors]
  simp only [maxwellDiracPhotonFiniteGraphPolynomial,
    Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro t _
  rw [maxwell_marked_linear_wick_scale]
  simp only [Fintype.card_coe, mul_pow]
  ring

/-- The polynomial degree counts charged interactions only. External
photons stay in the joint Wick coefficient at every degree. -/
theorem maxwell_dirac_photon_finite_coefficient_ordered
    (m L : ℝ) (s : Finset (MaxwellMomentum × Fin 4))
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    (maxwellDiracPhotonFiniteGraphPolynomial m L s ep em).coeff n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ q : Fin n → s, maxwellMarkedLinearDetWick
          (fun i j => (q i).val.1 - (q j).val.1)
          (fun i j => maxwellDiracVertexCoefficient m L (q i) (q j)) ep em := by
  classical
  have hc : (maxwellDiracPhotonFiniteGraphPolynomial m L s ep em).coeff n =
      Complex.I ^ n * ∑ t : Finset s, if t.card = n then
        maxwellMarkedLinearDetWick
          (fun i j : t => i.val.val.1 - j.val.val.1)
          (fun i j : t => maxwellDiracVertexCoefficient m L i.val j.val) ep em else 0 := by
    simp only [maxwellDiracPhotonFiniteGraphPolynomial, Polynomial.finset_sum_coeff,
      Polynomial.coeff_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.card = n
    · simp [ht]
    · simp only [if_neg ht, mul_zero]
  rw [hc, maxwell_marked_linear_minor_wick_ordered (fun i j : s => i.val.1 - j.val.1) (fun i j : s => maxwellDiracVertexCoefficient m L i.val j.val) ep em n]
  exact (mul_assoc _ _ _).symm

def maxwellPhotonClosedPairings (β : Type*) [Fintype β] (n : ℕ) :
    List (List ((Fin n ⊕ β) × (Fin n ⊕ β))) :=
  UV.CurvatureWick.matchings (Finset.univ.toList : List (Fin n ⊕ β)).length
    (Finset.univ.toList : List (Fin n ⊕ β))

def maxwellPhotonClosedSpinSum (m L : ℝ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ)
    (q : Fin n → MaxwellMomentum) : ℂ :=
  ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
    ((maxwellPhotonClosedPairings β n).map fun P =>
      maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P).sum

def maxwellPhotonClosedGraphCoefficient (m L : ℝ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) : ℂ :=
  (Complex.I ^ n * (n.factorial : ℂ)⁻¹) * ∑' q, maxwellPhotonClosedSpinSum m L ep em n q

theorem maxwell_photon_closed_wick_pairing_expansion {n : ℕ}
    (m L : ℝ) (q : Fin n → MaxwellMomentum) (a : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      maxwellMarkedVertexWick (fun i => q (σ i) - q i)
        (fun i => maxwellDiracVertexCoefficient m L (q (σ i), a (σ i)) (q i, a i)) ep em =
      ∑ μ : Fin n → Fin 4, ((maxwellPhotonClosedPairings β n).map fun P =>
        maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P).sum := by
  classical
  simp only [maxwellMarkedVertexWick, Finset.mul_sum, pairingSum,
    maxwellPhotonClosedPairings, maxwellMarkedClosedPairingAmplitude,
    List.sum_map_mul_left, mul_assoc]
  have same_univ (u v : Fintype (Fin n → Fin 4)) : @Finset.univ _ u = @Finset.univ _ v :=
    congrArg (@Finset.univ (Fin n → Fin 4)) (Subsingleton.elim u v)
  apply Finset.sum_congr (same_univ _ _)
  intro μ _
  rfl

theorem maxwell_dirac_photon_finite_coefficient_ordered_pairings
    (m L : ℝ) (s : Finset (MaxwellMomentum × Fin 4))
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    (maxwellDiracPhotonFiniteGraphPolynomial m L s ep em).coeff n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ q : Fin n → s, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellPhotonClosedPairings β n).map fun P =>
            maxwellMarkedClosedPairingAmplitude m L
              (fun i => (q i).val.1) (fun i => (q i).val.2) μ σ ep em P).sum := by
  classical
  rw [maxwell_dirac_photon_finite_coefficient_ordered]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  unfold maxwellMarkedLinearDetWick
  apply Finset.sum_congr rfl
  intro σ _
  exact maxwell_photon_closed_wick_pairing_expansion m L
    (fun i => (q i).val.1) (fun i => (q i).val.2) σ ep em

/-- A closed permutation is a literal charged incidence with no fixed
charged endpoints. External photon positions remain in the Wick list. -/
def maxwellPhotonClosedIncidence {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MaxwellGraphIncidence n 0 where
  incoming := (Equiv.sumEmpty (Fin n) (Fin 0)).symm
  outgoing := σ.trans (Equiv.sumEmpty (Fin n) (Fin 0)).symm
  incomingExternal := Fin.elim0
  outgoingExternal := Fin.elim0

omit [Fintype β] in
theorem maxwell_photon_closed_incidence_amplitude {n : ℕ}
    (m L : ℝ) (q : Fin n → MaxwellMomentum) (a μ : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) :
    maxwellMarkedGraphTupleAmplitude (maxwellPhotonClosedIncidence σ) m L
      ((Equiv.Perm.sign σ : ℤ) : ℂ) (fun i => a (σ i)) a μ ep em P q =
      maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P := by
  rfl

omit [Fintype β] in
/-- All actual fixed-mode marked closed graphs have absolutely
convergent unrestricted charged momentum sums. -/
theorem maxwell_photon_closed_tuple_absolute_sum {n : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (a μ : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) :
    (∑' q, ENNReal.ofReal ‖maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P‖) < ⊤ := by
  simpa only [maxwell_photon_closed_incidence_amplitude] using
    maxwell_marked_graph_tuple_absolute_sum hm hL (maxwellPhotonClosedIncidence σ)
      ((Equiv.Perm.sign σ : ℤ) : ℂ) (fun i => a (σ i)) a μ ep em P

omit [Fintype β] in
theorem maxwell_photon_closed_tuple_norm_summable {n : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (a μ : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) :
    Summable (fun q => ‖maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P‖) := by
  simpa only [maxwell_photon_closed_incidence_amplitude] using
    maxwell_marked_graph_tuple_norm_summable hm hL (maxwellPhotonClosedIncidence σ)
      ((Equiv.Perm.sign σ : ℤ) : ℂ) (fun i => a (σ i)) a μ ep em P

omit [Fintype β] in
theorem maxwell_photon_closed_tuple_summable {n : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (a μ : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) :
    Summable (fun q => maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P) :=
  (maxwell_photon_closed_tuple_norm_summable hm hL a μ σ ep em P).of_norm

omit [Fintype β] in
theorem maxwell_photon_closed_graph_cutoff_tendsto {n : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (a μ : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) :
    Tendsto (fun s : Finset MaxwellMomentum => ∑ q ∈ maxwellMatterTupleCutoff n s,
      maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P)
      atTop (𝓝 (∑' q, maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P)) :=
  (maxwell_photon_closed_tuple_summable hm hL a μ σ ep em P).hasSum.comp
    (maxwell_matter_tuple_cutoff_cofinal n)

private theorem photon_summable_list_map_sum {α γ : Type*} (l : List α) (f : α → γ → ℂ)
    (hf : ∀ i ∈ l, Summable (f i)) :
    Summable (fun b => (l.map fun i => f i b).sum) := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using (summable_zero : Summable (0 : γ → ℂ))
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add
      (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

private theorem photon_tsum_list_map_sum {α γ : Type*} (l : List α) (f : α → γ → ℂ)
    (hf : ∀ i ∈ l, Summable (f i)) :
    (∑' b, (l.map fun i => f i b).sum) = (l.map fun i => ∑' b, f i b).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, tsum_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [(hf a List.mem_cons_self).tsum_add
      (photon_summable_list_map_sum l f (fun i hi => hf i (List.mem_cons_of_mem a hi)))]
    rw [ih (fun i hi => hf i (List.mem_cons_of_mem a hi))]

theorem maxwell_photon_closed_spin_sum_summable {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    Summable (maxwellPhotonClosedSpinSum m L ep em n) := by
  classical
  apply summable_sum
  intro a _
  apply summable_sum
  intro σ _
  apply summable_sum
  intro μ _
  exact photon_summable_list_map_sum (maxwellPhotonClosedPairings β n) _
    (fun P _ => maxwell_photon_closed_tuple_summable hm hL a μ σ ep em P)

theorem maxwell_photon_closed_spin_sum_norm_summable {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    Summable (fun q => ‖maxwellPhotonClosedSpinSum m L ep em n q‖) :=
  (maxwell_photon_closed_spin_sum_summable hm hL ep em n).norm

theorem maxwell_photon_closed_coefficient_expansion {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    maxwellPhotonClosedGraphCoefficient m L ep em n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellPhotonClosedPairings β n).map fun P =>
            ∑' q, maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P).sum := by
  classical
  unfold maxwellPhotonClosedGraphCoefficient maxwellPhotonClosedSpinSum
  congr 1
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum (fun σ _ =>
    summable_sum (fun μ _ => photon_summable_list_map_sum (maxwellPhotonClosedPairings β n) _
      (fun P _ => maxwell_photon_closed_tuple_summable hm hL a μ σ ep em P))))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Summable.tsum_finsetSum (fun σ _ => summable_sum (fun μ _ =>
    photon_summable_list_map_sum (maxwellPhotonClosedPairings β n) _
      (fun P _ => maxwell_photon_closed_tuple_summable hm hL a μ σ ep em P)))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Summable.tsum_finsetSum (fun μ _ =>
    photon_summable_list_map_sum (maxwellPhotonClosedPairings β n) _
      (fun P _ => maxwell_photon_closed_tuple_summable hm hL a μ σ ep em P))]
  apply Finset.sum_congr rfl
  intro μ _
  exact photon_tsum_list_map_sum (maxwellPhotonClosedPairings β n) _
    (fun P _ => maxwell_photon_closed_tuple_summable hm hL a μ σ ep em P)

theorem maxwell_photon_full_spin_finite_coefficient (m L : ℝ)
    (s : Finset MaxwellMomentum) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ q ∈ maxwellMatterTupleCutoff n s, maxwellPhotonClosedSpinSum m L ep em n q := by
  classical
  rw [maxwell_dirac_photon_finite_coefficient_ordered_pairings]
  congr 1
  exact maxwell_full_spin_word_sum n s (fun q a =>
    ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
      ((maxwellPhotonClosedPairings β n).map fun P =>
        maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P).sum)

private theorem photon_finite_sum_list_map_sum {α γ : Type*} (s : Finset γ)
    (l : List α) (f : α → γ → ℂ) :
    (∑ b ∈ s, (l.map fun i => f i b).sum) =
      (l.map fun i => ∑ b ∈ s, f i b).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem maxwell_photon_full_spin_finite_coefficient_expanded (m L : ℝ)
    (s : Finset MaxwellMomentum) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellPhotonClosedPairings β n).map fun P =>
            ∑ q ∈ maxwellMatterTupleCutoff n s,
              maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P).sum := by
  classical
  rw [maxwell_photon_full_spin_finite_coefficient]
  congr 1
  unfold maxwellPhotonClosedSpinSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  exact photon_finite_sum_list_map_sum _ _ _

theorem maxwell_photon_full_spin_coefficients_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n)
      atTop (𝓝 (maxwellPhotonClosedGraphCoefficient m L ep em n)) := by
  simp only [maxwell_photon_full_spin_finite_coefficient, maxwellPhotonClosedGraphCoefficient]
  exact ((maxwell_photon_closed_spin_sum_summable hm hL ep em n).hasSum.comp
    (maxwell_matter_tuple_cutoff_cofinal n)).const_mul _

theorem maxwell_dirac_photon_cutoff_partition_eq_polynomial {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (s : Finset (MaxwellMomentum × Fin 4)) :
    maxwellDiracPhotonCutoffPartition hm hL ep em s =
      fun z => (maxwellDiracPhotonFiniteGraphPolynomial m L s ep em).eval z := by
  classical
  rw [maxwell_dirac_photon_cutoff_graph_eq hm hL ep em s]
  funext z
  exact (maxwell_dirac_photon_finite_polynomial_eval m L s ep em z).symm

theorem maxwell_dirac_photon_cutoff_taylor_eq_coefficient {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (s : Finset (MaxwellMomentum × Fin 4)) (n : ℕ) :
    iteratedDeriv n (maxwellDiracPhotonCutoffPartition hm hL ep em s) 0 /
      (n.factorial : ℂ) = (maxwellDiracPhotonFiniteGraphPolynomial m L s ep em).coeff n := by
  rw [maxwell_dirac_photon_cutoff_partition_eq_polynomial hm hL ep em s]
  exact complex_polynomial_taylor_coefficient _ n

/-- The actual fixed-depth Taylor coefficient with any fixed external
photon word is the unrestricted signed closed graph sum with the whole
joint positional Wick list. Its two independently proved cutoff limits
are identified by uniqueness. -/
theorem maxwell_dirac_photon_partition_taylor_eq_closed_graphs {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    iteratedDeriv n (maxwellDiracPhotonPartition hm hL ep em) 0 / (n.factorial : ℂ) =
      maxwellPhotonClosedGraphCoefficient m L ep em n := by
  have hsource : Tendsto (fun s : Finset MaxwellMomentum =>
      (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n)
      atTop (𝓝 (iteratedDeriv n (maxwellDiracPhotonPartition hm hL ep em) 0 /
        (n.factorial : ℂ))) := by
    simpa only [maxwell_dirac_photon_cutoff_taylor_eq_coefficient] using
      (maxwell_dirac_photon_taylor_coefficients_tendsto hm hL ep em n).comp
        maxwell_full_spin_cutoff_tendsto
  exact tendsto_nhds_unique hsource
    (maxwell_photon_full_spin_coefficients_tendsto hm hL ep em n)

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Photon coefficient audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_marked_linear_determinant_wick,
    `UV.ExpandedFredholm.maxwell_marked_linear_minor_wick_ordered,
    `UV.ExpandedFredholm.maxwell_marked_finite_det_principal_minors,
    `UV.ExpandedFredholm.maxwell_dirac_photon_finite_polynomial_eval,
    `UV.ExpandedFredholm.maxwell_dirac_photon_finite_coefficient_ordered,
    `UV.ExpandedFredholm.maxwell_dirac_photon_finite_coefficient_ordered_pairings,
    `UV.ExpandedFredholm.maxwell_photon_closed_incidence_amplitude,
    `UV.ExpandedFredholm.maxwell_photon_closed_tuple_absolute_sum,
    `UV.ExpandedFredholm.maxwell_photon_closed_tuple_norm_summable,
    `UV.ExpandedFredholm.maxwell_photon_closed_graph_cutoff_tendsto,
    `UV.ExpandedFredholm.maxwell_photon_closed_spin_sum_norm_summable,
    `UV.ExpandedFredholm.maxwell_photon_closed_coefficient_expansion,
    `UV.ExpandedFredholm.maxwell_photon_full_spin_finite_coefficient,
    `UV.ExpandedFredholm.maxwell_photon_full_spin_coefficients_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_photon_cutoff_partition_eq_polynomial,
    `UV.ExpandedFredholm.maxwell_dirac_photon_cutoff_taylor_eq_coefficient,
    `UV.ExpandedFredholm.maxwell_dirac_photon_partition_taylor_eq_closed_graphs]
  for name in roots do
    unless env.contains name do throwError "Missing photon coefficient root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved photon coefficient axiom {dependency}"
  Lean.logInfo m!"Photon coefficient roots passed: {roots.size}"
  Lean.logInfo m!"Photon coefficient namespace audit passed: {names.length}"
  Lean.logInfo m!"Photon coefficient transitive axioms: {state.axioms.toList}"

import UV.CompletionBorderedOrderedCoefficients
import UV.WilsonChargeElectricProbes
import UV.WilsonChargeWickProjectionHops
import UV.WilsonChargeMeasured

/-! Coefficients in the visit parameter of the finite charged Wilson action.
A closed visit uses a permutation of the ordered slots. Each open path
retains its two probe matrices and its sign at every hop. Electric
derivatives are taken in the same source before a signed direction or
a spatial integration variable is eliminated. -/

noncomputable section

namespace UV.WilsonCharge

open Matrix Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- Closed and open carrier words in the exact bordered polynomial, prior
to the common photon expectation. The expression also covers free paths. -/
theorem finite_wilson_visit_coefficient (mode : ι → TorusMode) (m w : ℝ)
    (h : Fin 4 → ℝ) (e : ℝ) (X : Fin 4 → Bool → Torus → ℝ)
    (readout : Matrix E (Fin 4 × ι) ℂ) (endpoint : Matrix (Fin 4 × ι) E ℂ) (k : ℕ) :
    let A := sampleSection mode m w h (fun j b x => phaseMark 0 e (X j b x))
    ((FormalBordered.borderedPolynomial A readout endpoint).det).coeff k =
      ∑ p ∈ Finset.antidiagonal k,
        ((p.1.factorial : ℂ)⁻¹ * ∑ q : Fin p.1 → Fin 4 × ι,
          ∑ τ : Equiv.Perm (Fin p.1), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i, A (q (τ i)) (q i)) *
        (∑ σ : Equiv.Perm E, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset E) p.2,
            ∏ i, ∑ q : Fin (lengths i + 1) → Fin 4 × ι,
              readout (σ i) (q 0) *
                (∏ v : Fin (lengths i), (-A) (q v.castSucc) (q v.succ)) *
                endpoint (q (Fin.last (lengths i))) i) := by
  intro A
  rw [FormalBordered.bordered_polynomial_closed_permutation_coefficient]
  simp_rw [FormalBordered.matrix_power_open_paths]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The Taylor coefficient uses every allocation of the labels, even when
several hit one visit or some visits carry no electric marks. -/
theorem place_marks_labelled (W : V → ℕ → ℂ) (p : ℕ) (counts : V → ℕ) :
    placeMarks W p counts =
      ∑ owner : Fin p → V, ∏ v,
        W v (counts v + ∑ i, if owner i = v then 1 else 0) := by
  classical
  induction p generalizing counts with
  | zero => simp [placeMarks]
  | succ p ih =>
    rw [placeMarks]
    simp_rw [ih]
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ : Fin (p+1) => V)).sum_comp]
    apply Finset.sum_congr rfl
    intro pair _
    apply Finset.prod_congr rfl
    intro v _
    rw [Fin.sum_univ_succ]
    rcases pair with ⟨first, rest⟩
    by_cases hv : first = v
    · subst first
      simp [Fin.consEquiv, add_assoc]
    · simp [Fin.consEquiv, Function.update_of_ne (Ne.symm hv), hv]

omit [Fintype ι] [DecidableEq ι] in
/-- Electric derivative of each product from the ordinary finite action. -/
theorem finite_wilson_word_marks (mode : ι → TorusMode) (m w : ℝ)
    (h : Fin 4 → ℝ) {X : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 normalizedTorusVolume)
    (row col : V → Fin 4 × ι) (p : ℕ) (e : ℝ) :
    let A := fun n t => sampleSection mode m w h (fun j b x => phaseMark n t (X j b x))
    iteratedDeriv p (fun t => ∏ v, A 0 t (row v) (col v)) e =
      ∑ owner : Fin p → V, ∏ v, A (∑ i, if owner i = v then 1 else 0) e (row v) (col v) := by
  intro A
  have step (v : V) (n : ℕ) (t : ℝ) :
      HasDerivAt (fun s => A n s (row v) (col v)) (A (n+1) t (row v) (col v)) t := by
    simp only [A, sample_section_at_order mode m w h mx mom]
    exact section_entry_deriv mode m w h mx mom n t (row v) (col v)
  rw [scalar_product_orders _ step]
  simpa only [Pi.zero_apply, zero_add] using
    place_marks_labelled (fun v n => A n e (row v) (col v)) p 0

/-- The literal principal inverse and the spin matrix of a directed hop. -/
def finiteVisitSpin {ι : Type*} (mode : ι → TorusMode) (m w : ℝ) (h : Fin 4 → ℝ)
    (i k : Fin 4 × ι) (a : Fin 4 × Bool) : ℂ :=
  (wilsonPrincipal m w (mode i.2) : ℂ)⁻¹ *
    wilsonVisitSpin a.1 (portSign a.2) (h a.1) w i.1 k.1

omit [Fintype ι] [DecidableEq ι] in
theorem finite_wilson_entry_directions (mode : ι → TorusMode) (m w : ℝ) (h : Fin 4 → ℝ)
    (F : Fin 4 → Bool → Torus → ℂ) (i k : Fin 4 × ι) :
    sampleSection mode m w h F i k =
      ∑ a : Fin 4 × Bool, finiteVisitSpin mode m w h i k a *
        sampleHop (mode i.2) (mode k.2) a.1 (portSign a.2 * h a.1) (F a.1 a.2) := by
  simp only [sampleSection, finiteVisitSpin, Fintype.sum_prod_type, Fintype.sum_bool,
    portSign, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Spin-resolved, positional representation of an actual marked Wilson
word at zero electric coupling. No surjectivity of the mark assignment
is required at fixed visit order. -/
theorem finite_wilson_word_positions (mode : ι → TorusMode) (m w : ℝ)
    (h : Fin 4 → ℝ) (X : Fin 4 → Bool → Torus → ℝ)
    {p : ℕ} (owner : Fin p → V) (row col : V → Fin 4 × ι) :
    let degree := fun v => (univ.filter (fun i => owner i = v)).card
    (∏ v, sampleSection mode m w h (fun j b x => phaseMark (degree v) 0 (X j b x))
      (row v) (col v)) =
      ∑ a : V → Fin 4 × Bool, (∏ v, finiteVisitSpin mode m w h (row v) (col v) (a v)) *
        ∫ x : V → Torus, (markedHopPhase (V := V) p (fun v => (a v).1) (fun v => mode (col v).2)
          (fun v => portSign (a v).2 * h (a v).1) *
          chargedProjection (fun v : V => mode (row v).2) (fun v => mode (col v).2) x) *
          ((∏ i : Fin p, X (a (owner i)).1 (a (owner i)).2 (x (owner i)) : ℝ) : ℂ)
            ∂Measure.pi (fun _ : V => normalizedTorusVolume) := by
  intro degree
  simp only [finite_wilson_entry_directions, Fintype.prod_sum, prod_mul_distrib]
  apply sum_congr rfl
  intro a _
  congr 1
  exact sampleHop_phase_jet_product owner (fun v => (a v).1)
    (fun v => mode (row v).2) (fun v => mode (col v).2)
    (fun v => portSign (a v).2 * h (a v).1) (fun v => X (a v).1 (a v).2)

end UV.WilsonCharge

import UV.WindingDiracJoint
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.MvPolynomial.Eval

/-! Coefficient extraction in independent formal amplitudes. A repeated
profile is allowed. The square-free derivative keeps every ordering and
every ordered contact and kills all words with too many insertions. -/
noncomputable section

open MeasureTheory Real Set UV.MarkedRoot.OrderedAction UV.ExtendNativeHolonomy
open scoped Matrix.Norms.L2Operator ENNReal Topology
namespace UV.ChargedWord

variable {n r : ℕ}

def degree (l : List (Fin n)) := Multiset.toFinsupp (l : Multiset (Fin n))

def order (n : ℕ) := degree (List.ofFn (id : Fin n → Fin n))

private theorem degree_prod (z : Fin n → ℂ) (l : List (Fin n)) :
    (degree l).prod (fun i j => z i ^ j) = (l.map z).prod := by
  induction l with
  | nil => simp [degree]
  | cons i l ih =>
    have he : degree (i :: l) = Finsupp.single i 1 + degree l := by
      unfold degree
      rw [show (↑(i :: l) : Multiset (Fin n)) = {i} + (l : Multiset (Fin n)) by simp,
        Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    rw [he, Finsupp.prod_add_index' (fun i => pow_zero (z i)) (fun i => pow_add (z i)),
      Finsupp.prod_single_index (h := fun i (j : ℕ) => z i ^ j) (pow_zero _), pow_one, ih, List.map_cons, List.prod_cons]

def series (u : Axes n) (q : Wave n) (t : ℝ) (a : Fin (r+1) → ℝ)
    (k : OSFourSpace) (F : OSFourSpace → DiracMatrix) : MvPolynomial (Fin n) ℂ :=
  ∑ v : Fin r → Block n, MvPolynomial.monomial (degree ((List.ofFn v).flatMap legs))
    (kernel u q v a t k * F (k + route q v (Fin.last r))).trace

theorem evaluate_series (u : Axes n) (q : Wave n) (z : Fin n → ℂ) (t : ℝ)
    (a : Fin (r+1) → ℝ) (k : OSFourSpace) (F : OSFourSpace → DiracMatrix) :
    MvPolynomial.eval z (series u q t a k F) = (evolve u q z t F r a k).trace := by
  rw [series, map_sum, expansion, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hh (l : List (Block n)) :
      ((l.flatMap legs).map z).prod = (l.map (weight z)).prod := by
    induction l with
    | nil => simp
    | cons b l ih => rcases b with i | ⟨i,j⟩ <;> simp [legs, weight, ih, mul_assoc]
  rw [MvPolynomial.eval_monomial, degree_prod, hh, List.map_ofFn, List.prod_ofFn,
    term, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rfl

open Classical in
theorem polarized_trace (u : Axes (n+1)) (x : Wave n) (t : ℝ) (a : Fin (r+1) → ℝ)
    (k : OSFourSpace) :
    let q := momentumExteriorTransfers x
    MvPolynomial.coeff (order (n+1)) (series u q t a k (fun _ => 1)) =
      ∑ v : Fin r → Block (n+1), if multilinear v then heat u q v a t k else 0 := by
  dsimp only [series]
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro v _
  have he : degree ((List.ofFn v).flatMap legs) = order (n+1) ↔ multilinear v := by
    rw [order, degree, degree, Multiset.toFinsupp.injective.eq_iff, Multiset.coe_eq_coe]
    rfl
  simp only [MvPolynomial.coeff_monomial, he, Matrix.mul_one, kernel_trace]

theorem terminates (u : Axes n) (q : Wave n) (t : ℝ) (a : Fin (r+1) → ℝ)
    (k : OSFourSpace) (F : OSFourSpace → DiracMatrix) (h : n < r) :
    MvPolynomial.coeff (order n) (series u q t a k F) = 0 := by
  rw [series, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro v _
  rw [MvPolynomial.coeff_monomial, if_neg]
  unfold degree order
  exact fun he => (not_le.mpr h) (order_bound (v := v)
    (Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective he)))

variable {E : Type} [NormedAddCommGroup E] (C : NormalCircle E)

open Classical in
theorem all_orders (u : Axes (n+1)) (Z : ℕ → ℂ) (f : Profiles (n+1)) (θ : ℝ) (d : ℕ) :
    (∑ r ∈ Finset.range (n+2), ∑ v : Fin r → Block (n+1),
      if multilinear v then ∫⁻ y, ‖marked C u v (momentumExteriorTransfers (n := n)) (Z r)
        (fun x => fields f (momentumExteriorTransfers x)) θ d y‖ₑ ∂law r volume else 0) < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro r _
  apply ENNReal.sum_lt_top.mpr
  intro v _
  split
  · exact (charged_coefficient C u v (Z r) f θ d).hasFiniteIntegral
  · exact ENNReal.zero_lt_top

open UV.RawDirac UV.RootMagneticLandauTransform UV.RootMagneticLocalTrace

/-- For every holonomy, any density that is the bare local B² coefficient
of this relative trace fails to be integrable at the lower endpoint. -/
theorem contractible_divergence (θ : ℝ) (S : Set (ℝ × Transverse))
    (hS : MeasurableSet S) (hf : spatialMeasure S ≠ ∞) (hv : spatialMeasure.real S ≠ 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ g : ℝ → ℝ, (∀ t, 0 < t →
      Filter.Tendsto (fun B => normalHeatTrace C t θ * relativeHeat B C.mass t S hS / (2*t) / B^2)
        (𝓝[≠] (0:ℝ)) (𝓝 (g t))) ∧ ¬ IntegrableOn g (Ioo 0 T) :=
  ⟨_, fun _ ht => magnetic_limit C θ ht S hS hf hv, charged_magnetic_proper_diverges C θ hT⟩

end UV.ChargedWord

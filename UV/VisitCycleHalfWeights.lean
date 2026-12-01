import UV.VisitCycleDiagonalWords
import UV.VisitCycleNuclearPivot

/-! Noncommuting paths with bounded, Hilbert-Schmidt and nuclear arrows.
Weights are recorded in half units. Operators act on a common ambient
Hilbert space, in the original traversal order. -/
noncomputable section
namespace UV.VisitCycle
open UV.ThermalPair.Duhamel UV.SectorPlane
universe w
variable {H V E : Type*} {J : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete summable rank-one expansion of some finite cost. -/
def HasNuclearExpansion (A : Op H) : Prop := ∃ (I : Type w) (K : ℝ), NuclearCost I A K

private abbrev HS (b : HilbertBasis J ℂ H) (A : Op H) := Summable (fun j => ‖A (b j)‖^2)

omit [CompleteSpace H] in
private theorem hs_left (b : HilbertBasis J ℂ H) (A B : Op H) (h : HS b B) : HS b (A*B) := by
  apply (h.mul_left (‖A‖^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro i
  exact (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (B (b i))) 2).trans_eq (mul_pow ..)

private theorem hs_right (b : HilbertBasis J ℂ H) (A B : Op H) (h : HS b A) : HS b (A*B) := by
  have h' := hs_left b B.adjoint A.adjoint (SlabKernel.square_adjoint_columns b A h)
  have k := SlabKernel.square_adjoint_columns b _ h'
  simpa only [show B.adjoint*A.adjoint=B.adjoint.comp A.adjoint from rfl,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] using k

private theorem nuclear_sandwich {A : Op H} (h : HasNuclearExpansion.{w} A) (L R : Op H) :
    HasNuclearExpansion.{w} (L*A*R) := by
  obtain ⟨I,K,c⟩ := h
  exact ⟨I,_,c.sandwich L R⟩

private theorem hs_pair (b : HilbertBasis J ℂ H) (A B : Op H) (a : HS b A) (c : HS b B) :
    HasNuclearExpansion.{w} (A*B) := by
  obtain ⟨h,s⟩ := SlabKernel.nuclear_product b B A c a
  exact ⟨J,_,_,_,h,le_rfl,s⟩

private theorem list_classes (b : HilbertBasis J ℂ H) (wgt : E → ℕ) (A : E → Op H)
    (half : ∀ e, wgt e = 1 → HS b (A e))
    (whole : ∀ e, 2 ≤ wgt e → HasNuclearExpansion.{w} (A e)) (path : List E) :
    (1 ≤ (path.map wgt).sum → HS b (path.map A).prod) ∧
    (2 ≤ (path.map wgt).sum → HasNuclearExpansion.{w} (path.map A).prod) := by
  induction path with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    have pos (h : 1 ≤ wgt e) : HS b (A e) := by
      by_cases one : wgt e=1
      · exact half e one
      · obtain ⟨_,_,n⟩ := whole e (by omega)
        exact nuclear_square_columns n b
    constructor
    · intro h
      by_cases w : 1 ≤ wgt e
      · exact hs_right b _ _ (pos w)
      · exact hs_left b _ _ (ih.1 (by omega))
    · intro h
      by_cases w : 2 ≤ wgt e
      · simpa only [one_mul] using nuclear_sandwich (whole e w) 1 (t.map A).prod
      by_cases v : 2 ≤ (t.map wgt).sum
      · simpa only [mul_one] using nuclear_sandwich (ih.2 v) (A e) 1
      · exact hs_pair b _ _ (pos (by omega)) (ih.1 (by omega))

private theorem Word.half_units [Fintype V] {src dst : E → V} (wgt : E → ℕ)
    (cycles : ∀ {l}, ∀ W : Word src dst l, W.SimpleCycle → 1 ≤ W.weight (fun e => (wgt e : ℝ)/2))
    {n : ℕ} (W : Word src dst n)
    (h : Fintype.card V ≤ n ∨ (0 < n ∧ W.vertex 0 = W.vertex (Fin.last n))) :
    2 ≤ ∑ i, wgt (W.edge i) := by
  have hit := W.weight_ge_one _ (fun e => by positivity) cycles h
  simp only [Word.weight,←Finset.sum_div,le_div_iff₀ (by norm_num : (0:ℝ)<2),one_mul] at hit
  exact_mod_cast hit

/-- For weights 0, 1/2 and 1, the simple-cycle test implies a nuclear
product on every nonempty closed or sufficiently long path. Factors can
be nonnormal, noncommuting, and repeated. No operator-norm chart is needed
for this pathwise conclusion. -/
theorem Word.half_weight_action_nuclear [Fintype V] {src dst : E → V}
    (b : HilbertBasis J ℂ H) (wgt : E → ℕ) (A : E → Op H)
    (half : ∀ e, wgt e = 1 → Summable (fun j => ‖A e (b j)‖^2))
    (whole : ∀ e, 2 ≤ wgt e → HasNuclearExpansion.{w} (A e))
    (cycles : ∀ {l}, ∀ W : Word src dst l, W.SimpleCycle → 1 ≤ W.weight (fun e => (wgt e : ℝ)/2))
    {n : ℕ} (W : Word src dst n)
    (h : Fintype.card V ≤ n ∨ (0 < n ∧ W.vertex 0 = W.vertex (Fin.last n))) :
    HasNuclearExpansion.{w} (W.action A) := by
  have hw := W.half_units wgt cycles h
  apply (list_classes b wgt A half whole (List.ofFn W.edge).reverse).2
  simpa only [List.map_reverse,List.sum_reverse,List.map_ofFn,List.sum_ofFn,Function.comp_apply] using hw

/-- Bounded Schur factors may be inserted independently at every occurrence
of an arrow, including distinct occurrences of the same arrow. -/
theorem Word.half_weight_insertions_nuclear [Fintype V] {src dst : E → V}
    (b : HilbertBasis J ℂ H) (wgt : E → ℕ) (A : E → Op H)
    (half : ∀ e, wgt e = 1 → Summable (fun j => ‖A e (b j)‖^2))
    (whole : ∀ e, 2 ≤ wgt e → HasNuclearExpansion.{w} (A e))
    (cycles : ∀ {l}, ∀ W : Word src dst l, W.SimpleCycle → 1 ≤ W.weight (fun e => (wgt e : ℝ)/2))
    {n : ℕ} (W : Word src dst n)
    (h : Fintype.card V ≤ n ∨ (0 < n ∧ W.vertex 0 = W.vertex (Fin.last n)))
    (L R : Fin n → Op H) :
    HasNuclearExpansion.{w} (List.ofFn (fun i => L i * A (W.edge i) * R i)).reverse.prod := by
  let F (i : Fin n) := L i * A (W.edge i) * R i
  have hw := W.half_units wgt cycles h
  have m := (list_classes b (fun i => wgt (W.edge i)) F
    (fun i hi => hs_right b _ _ (hs_left b _ _ (half _ hi)))
    (fun i hi => nuclear_sandwich (whole _ hi) (L i) (R i)) (List.ofFn (id : Fin n → Fin n)).reverse).2
  simpa [List.map_reverse,List.map_ofFn,List.sum_ofFn,F,Function.comp_def] using
    m (by simpa [List.map_reverse,List.map_ofFn,List.sum_ofFn,Function.comp_def] using hw)

end UV.VisitCycle

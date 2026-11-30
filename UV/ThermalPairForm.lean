import UV.ThermalPairDepth
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Gibbs trace comparison directly on the interacting eigenvectors in a
free occupation basis. This proof needs no common ordering of the two spectra. -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace ENNReal

private theorem overlap_parseval {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (v : H) (hv : ‖v‖=1) :
    HasSum (fun j => ‖⟪b j,v⟫‖^2) 1 := by
  simpa only [b.repr_apply_apply,ENNReal.toReal_ofNat,rpow_two,
    LinearIsometryEquiv.norm_map,hv,one_pow] using
    lp.hasSum_norm (show 0<(2:ℝ≥0∞).toReal by norm_num) (b.repr v)

/-- Trace comparison from the free form expectation on each interacting
eigenvector. Both the free and the interacting eigenbases include all
multiplicities. Their index types can be different. -/
theorem thermal_trace_of_form {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (v : HilbertBasis κ ℂ H)
    {β : ℝ} (hβ : 0<β) (cost : ℝ) (F : ι → ℝ) (E : κ → ℝ)
    (hfree : Summable (fun j => exp (-β*F j)))
    (hdom : ∀ i, Summable (fun j => ‖⟪b j,v i⟫‖^2*F j))
    (hform : ∀ i, (∑' j, ‖⟪b j,v i⟫‖^2*F j)-cost ≤ E i) :
    Summable (fun i => exp (-β*E i)) ∧
      (∑' i, exp (-β*E i)) ≤ exp (β*cost)*(∑' j, exp (-β*F j)) := by
  let P := fun (i : κ) (j : ι) => ‖⟪b j,v i⟫‖^2
  let q := fun j => exp (-β*F j)
  have row (i : κ) : HasSum (P i) 1 := overlap_parseval b _ (v.orthonormal.norm_eq_one i)
  have col (j : ι) : HasSum (fun i => P i j) 1 := by
    apply (overlap_parseval v _ (b.orthonormal.norm_eq_one j)).congr_fun
    intro i; dsimp [P]; rw [norm_inner_symm]
  have nonneg (i j) : 0≤P i j := sq_nonneg _
  have bounded (i j) : P i j≤1 := (row i).tsum_eq ▸ (row i).summable.le_tsum j (fun n _ => nonneg i n)
  let T := fun (i : κ) (j : ι) => P i j*q j
  have tsum (i : κ) : Summable (T i) := by
    apply hfree.of_nonneg_of_le (fun j => mul_nonneg (nonneg i j) (exp_pos _).le)
    intro j; exact mul_le_of_le_one_left (exp_pos _).le (bounded i j)
  have jensen (i) : exp (-β*(∑' j, P i j*F j)) ≤ ∑' j, T i j := by
    let X := -β*(∑' j, P i j*F j)
    have hL := (((row i).mul_left (1-X)).sub ((hdom i).hasSum.mul_left β)).mul_left (exp X)
    have lbound (j) : exp X*((1-X)*P i j-β*(P i j*F j)) ≤ T i j := by
      have tangent := mul_le_mul_of_nonneg_left (add_one_le_exp (-β*F j-X)) (mul_nonneg (nonneg i j) (exp_pos X).le)
      rw [mul_assoc (P i j) (exp X) (exp _),←exp_add,show X + (-β*F j-X) = -β*F j by ring] at tangent
      exact (by ring : exp X*((1-X)*P i j-β*(P i j*F j))=(P i j*exp X)*(-β*F j-X+1)).le.trans tangent
    have result := hasSum_le lbound hL (tsum i).hasSum
    change exp X ≤ _
    apply le_trans _ result
    dsimp [X,P] at *
    apply le_of_eq; ring
  have each (i) : exp (-β*E i) ≤ exp (β*cost)*(∑' j, T i j) := by
    have h := hform i
    calc
      _ ≤ exp (β*cost+(-β*(∑' j, P i j*F j))) := by
        apply exp_le_exp.mpr
        change (∑' j, P i j*F j)-cost≤E i at h
        nlinarith only [mul_le_mul_of_nonneg_left h hβ.le]
      _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_left (jensen i) (exp_pos _).le
  have partialSum (S : Finset κ) : ∑ i ∈ S, exp (-β*E i) ≤ exp (β*cost)*(∑' j,q j) := by
    calc
      _ ≤ ∑ i ∈ S, exp (β*cost)*(∑' j,T i j) := Finset.sum_le_sum (fun i _ => each i)
      _ = exp (β*cost)*(∑' j, ∑ i ∈ S, T i j) := by
        rw [← Finset.mul_sum, Summable.tsum_finsetSum (fun i (_ : i∈S) => tsum i)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        apply (summable_sum (fun i (_ : i∈S) => tsum i)).tsum_le_tsum _ hfree
        intro j
        have hc := (col j).summable.sum_le_tsum S (fun i _ => nonneg i j)
        rw [(col j).tsum_eq] at hc
        change ∑ i ∈ S, P i j*q j ≤ q j
        rw [←Finset.sum_mul]
        exact mul_le_of_le_one_left (exp_pos _).le hc
  have summ := summable_of_sum_le (fun i => (exp_pos (-β*E i)).le) partialSum
  exact ⟨summ,summ.tsum_le_of_sum_le partialSum⟩

/-- A complete interacting eigenbasis on the form domain suffices for the
partition test on the torus. No eigenvalue-by-eigenvalue comparison or choice
of matching multiplicities is assumed. -/
theorem thermal_form_partition {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Countable κ] [Nonempty κ]
    (b : HilbertBasis FreeOccupation ℂ H) (v : ℝ → HilbertBasis κ ℂ H)
    {d m β D A C δ g : ℝ} (hd : 0<d) (hm : 0<m) (hβ : 0<β) (hD : 0<D) (hA : 0<A)
    (hg : |g|<sqrt (A/(β*D))) (hC : 0≤C) (hδ : 0<δ) (w : ℝ → ℝ)
    (hw : IntegrableOn w (Ioc 0 1)) (hw0 : ∀ r∈Ioc 0 1, 0≤w r) (hw1 : ∫ r in Ioc 0 1, w r = 1)
    (htip : ∀ r∈Ioc 0 1, r≤δ → w r≤C*r^4*exp (-A/r^3))
    (E : ℝ → κ → ℝ) (hE : ∀ i, Measurable (fun r => E r i))
    (hdom : ∀ r∈Ioc 0 1, ∀ i, Summable (fun j => ‖⟪b j,v r i⟫‖^2*freeEnergy d m j))
    (hform : ∀ r∈Ioc 0 1, ∀ i, (∑' j, ‖⟪b j,v r i⟫‖^2*freeEnergy d m j)-D*g^2/r^3 ≤ E r i) :
    let Z := traceAt β E
    (∀ r∈Ioc 0 1, Z r=∑' i, exp (-β*E r i)) ∧
      (∀ n : ℕ, IntegrableOn (fun r => w r*Z r*r⁻¹^n) (Ioc 0 1)) ∧
      0<(∫ r in Ioc 0 1, w r*Z r) ∧ IsProbabilityMeasure (weightedDepth w Z) := by
  apply thermal_partition_from_trace hβ hD hA hg hC hδ w hw hw0 hw1 htip
    (tsum_nonneg (fun j => (exp_pos (-β*freeEnergy d m j)).le)) E hE
  intro r hr
  obtain ⟨sum,bound⟩ := thermal_trace_of_form b (v r) hβ _ _ (E r)
    (free_reference_gibbs hd hm hβ) (hdom r hr) (hform r hr)
  exact ⟨sum,bound.trans_eq (mul_comm ..)⟩

end UV.ThermalPair

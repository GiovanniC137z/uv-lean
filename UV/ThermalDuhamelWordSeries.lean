import UV.ThermalDuhamelIntegralTrace
import UV.ContinueWilsonGraphHopSum

/-! Finite ordered words of absolutely summed insertions. The projection
to a thermal diagonal commutes with the sum when the leading heat is nuclear. -/

noncomputable section
namespace UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- The infinite sum of each insertion can be multiplied in the original
order and written as one absolutely convergent sum over all mode choices. -/
theorem word_mode_sum [Countable ι] {n : ℕ} (Q : Fin n → ι → Op H)
    (sm : ∀ i, Summable (fun j => ‖Q i j‖)) :
    Summable (fun z : Fin n → ι => ‖word (fun i => Q i (z i))‖) ∧
      (∑' z : Fin n → ι, word (fun i => Q i (z i)))=word (fun i => ∑' j, Q i j) := by
  classical
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have absum : Summable (fun z : Fin n → ι => ‖word (fun i => Q i (z i))‖) :=
    (UV.wilson_summable_product (fun i j => norm_nonneg (Q i j)) sm).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun z => word_norm _ _ (fun _ => le_rfl))
  refine ⟨absum,?_⟩
  induction n with
  | zero => simp [word]
  | succ n ih =>
    let R := fun (z : Fin n → ι) => word (fun i => Q i.succ (z i))
    let e : ι × (Fin n → ι) ≃ (Fin (n+1) → ι) := Fin.insertNthEquiv (fun _ : Fin (n+1) => ι) 0
    have ec (p : ι × (Fin n → ι)) : e p=Fin.cons p.1 p.2 :=
      Fin.insertNth_zero (α := fun _ : Fin (n+1) => ι) p.1 p.2
    have eq (p : ι × (Fin n → ι)) : word (fun i => Q i (e p i))=Q 0 p.1*R p.2 := by
      simp only [ec,word,Fin.cons_zero,Fin.cons_succ,R]
    have all : Summable (fun p : ι × (Fin n → ι) => Q 0 p.1*R p.2) :=
      (e.summable_iff.mpr absum.of_norm).congr eq
    have tailSum : Summable (fun z => ‖R z‖) :=
      (UV.wilson_summable_product (fun (i : Fin n) j => norm_nonneg (Q i.succ j))
        (fun i => sm i.succ)).of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun z => word_norm _ _ (fun _ => le_rfl))
    have tails := ih (fun i => Q i.succ) (fun i => sm i.succ) tailSum
    let D := word (fun i : Fin n => ∑' j, Q i.succ j)
    have row (j : ι) : (∑' z, Q 0 j*R z)=Q 0 j*D := by
      rw [show D=(∑' z,R z) from tails.symm]
      exact ((ContinuousLinearMap.mul ℂ (Op H) (Q 0 j)).map_tsum tailSum.of_norm).symm
    rw [←e.tsum_eq]
    simp_rw [eq,all.tsum_prod,row]
    exact (((ContinuousLinearMap.mul ℂ (Op H)).flip D).map_tsum (sm 0).of_norm).symm

/-- With the trace-class heat held fixed at the left of the word, taking
its diagonal trace is a bounded linear functional of the rest of the word. -/
def NuclearCost.traceAfter {κ : Type*} {P : Op H} {C : ℝ} (h : NuclearCost ι P C)
    (b : HilbertBasis κ ℂ H) : Op H →L[ℂ] ℂ := by
  have diag (A : Op H) : Summable (fun j => ‖⟪b j,(P*A) (b j)⟫‖) ∧
      (∑' j, ‖⟪b j,(P*A) (b j)⟫‖)≤C*‖A‖ := by
    simpa only [one_mul,norm_one] using (h.sandwich 1 A).diagonal b
  let L : Op H →ₗ[ℂ] ℂ := {
    toFun := fun A => diagonalTrace b (P*A)
    map_add' := fun A B => by
      simp only [diagonalTrace,mul_add,ContinuousLinearMap.add_apply,inner_add_right]
      exact (diag A).1.of_norm.tsum_add (diag B).1.of_norm
    map_smul' := fun a A => by
      simp only [diagonalTrace,mul_smul_comm,ContinuousLinearMap.smul_apply,inner_smul_right,
        RingHom.id_apply,smul_eq_mul,tsum_mul_left] }
  exact L.mkContinuous C (fun A => (norm_tsum_le_tsum_norm (diag A).1).trans (diag A).2)

/-- The physical time word may be expanded by independent mode choices
inside its full Hilbert trace at each strictly positive gap. -/
theorem nuclear_word_mode_sum [Countable ι] {κ ξ : Type*} {P : Op H} {C : ℝ}
    (h : NuclearCost ξ P C) (b : HilbertBasis κ ℂ H)
    {n : ℕ} (Q : Fin n → ι → Op H) (sm : ∀ i, Summable (fun j => ‖Q i j‖)) :
    Summable (fun z : Fin n → ι => ‖diagonalTrace b (P*word (fun i => Q i (z i)))‖) ∧
      diagonalTrace b (P*word (fun i => ∑' j, Q i j)) =
        ∑' z : Fin n → ι, diagonalTrace b (P*word (fun i => Q i (z i))) := by
  obtain ⟨hs,eq⟩ := word_mode_sum Q sm
  let L := h.traceAfter b
  refine ⟨(hs.mul_left ‖L‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => L.le_opNorm (word (fun i => Q i (z i)))),?_⟩
  change L (word (fun i => ∑' j,Q i j)) = ∑' z : Fin n → ι, L (word (fun i => Q i (z i)))
  rw [←eq,L.map_tsum hs.of_norm]

omit [CompleteSpace H] [Nontrivial H] in
theorem word_smul {n : ℕ} (a : Fin n → ℂ) (F : Fin n → Op H) :
    word (fun i => a i • F i) = (∏ i, a i) • word F := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    simp only [word,ih,smul_mul_assoc,mul_smul_comm,mul_smul]
    exact smul_comm _ _ _

end UV.ThermalPair.Duhamel

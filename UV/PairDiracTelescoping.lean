import UV.PairDiracWords

/-! A finite transfer is factored exactly, even at zero length,
with a continuous extension in its chosen direction. Each
resolvent is varied, including every distinguished factor. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X : Type} [TopologicalSpace X] {n : ℕ} {F : Symbol X}

theorem take_mark {r : X → ℝ} {v : X → Momentum}
    (hr : Continuous r) (hv : Continuous v) (hn : ∀ x,‖v x‖≤1)
    (h : Word X n F) :
    ∃ G, Word X n G ∧ ∀ x k, F x (k+r x • v x)-F x k=r x • G x k := by
  let q := fun x => r x • v x
  have hq : Continuous q := hr.smul hv
  have hs := Word.spin hv hn
  induction h with
  | vanish n => exact ⟨_,.vanish n,by simp⟩
  | id => exact ⟨_,.vanish 0,by simp⟩
  | spin => exact ⟨_,.vanish 0,by simp⟩
  | @pole z s hz p hp =>
    refine ⟨_, ((Word.pole s hz (hq.add hp)).mul hs).mul (Word.pole s hz hp),?_⟩
    intro x k
    dsimp only
    rw [show k+r x • v x+p x=k+p x+r x • v x by abel,kernel_shift,diracSlash_real_smul,
      mul_smul_comm,smul_mul_assoc,real_spin]
    rw [add_assoc,add_comm (p x)]
  | @anchor p hp =>
    refine ⟨_, ((Word.pole (z:=fun _ : X => 0) true continuous_const
      (hq.add hp)).mul hs).mul (Word.anchor hp),?_⟩
    intro x k
    dsimp only
    rw [show k+r x • v x+p x=k+p x+r x • v x by abel,kernel_shift,diracSlash_real_smul,
      mul_smul_comm,smul_mul_assoc,real_spin]
    rw [add_assoc,add_comm (p x)]
    rfl
  | neg _ i =>
    obtain ⟨A,hA,eA⟩ := i
    refine ⟨_,hA.neg,?_⟩
    intro x k
    dsimp only
    rw [smul_neg,← eA,neg_sub_neg,neg_sub]
  | add _ _ i j =>
    obtain ⟨A,hA,eA⟩ := i
    obtain ⟨B,hB,eB⟩ := j
    refine ⟨_,hA.add hB,?_⟩
    intro x k
    rw [add_sub_add_comm,eA,eB,smul_add]
  | @mul a b A B hA hB i j =>
    obtain ⟨C,hC,eC⟩ := i
    obtain ⟨D,hD,eD⟩ := j
    refine ⟨_,((shift hq hA).mul hD).add (hC.mul hB),?_⟩
    intro x k
    rw [smul_add,← mul_smul_comm,← smul_mul_assoc,← eD,← eC]
    simp only [drag,q,mul_sub,sub_mul]
    abel

end UV.PairPlane.Diagonal

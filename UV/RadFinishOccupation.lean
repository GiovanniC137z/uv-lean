import UV.RadFinishOperator
import UV.ThermalPairOccupationSign

/-! Pauli blocking on the full finite-occupation basis in fixed singular
coordinates. The two members of a slot are ordered consecutively. In that
basis the two creation signs cancel, even in the presence of blocked slots.
The normal wave function is not frozen by the change of basis. -/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexInnerProductSpace Topology ENNReal
namespace UV.RadFinish
open SectorPlane RevisionPairThreshold

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ} {P : Hop S R}

abbrev Raw (I : Type) := Finset I × Finset I

structure Block (I : Type) where
  p : Finset I
  h : Finset I
  exclusive : ∀ i, i ∈ p → i ∉ h

theorem adjacent_sign {J : Type} [LinearOrder J] {p h : J} (hp : p < h)
    (hadj : ∀ j : J, j < h → j ≠ p → j < p) (s : Finset J) (fresh : p ∉ s) :
    ThermalPair.Occupation.sign p (insert h s) * ThermalPair.Occupation.sign h s = 1 := by
  have he : (insert h s).filter (· < p) = s.filter (· < h) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert]
    exact ⟨by rintro ⟨rfl | hj,hl⟩; exact (not_lt.mpr hp.le hl).elim; exact ⟨hj,hl.trans hp⟩,
      fun hj => ⟨Or.inr hj.1, hadj _ hj.2 (by rintro rfl; exact fresh hj.1)⟩⟩
  unfold ThermalPair.Occupation.sign
  rw [← Complex.ofReal_mul]
  have hh : ThermalPair.Occupation.parity p (insert h s) = ThermalPair.Occupation.parity h s := by
    rw [ThermalPair.Occupation.parity,ThermalPair.Occupation.parity, he]
  rw [hh,ThermalPair.Occupation.parity_mul_self,Complex.ofReal_one]

namespace Block
variable (B : Block I)

def empty : Block I := ⟨∅,∅,by simp⟩
def allowed (d : Finset I) : Prop := ∀ i ∈ d, i ∉ B.p ∧ i ∉ B.h

def signs : Finset (I ⊕ I) := B.p.disjSum B.h
def charge : ℤ := (B.p.card:ℤ) - B.h.card
def momentum (S : Slots I) : Spatial := ∑ i ∈ B.p, S.k i - ∑ i ∈ B.h, S.k i
def energy (S : Slots I) (m : ℝ) :=
  ∑ i ∈ B.p, massiveEnergy m (S.k i) + ∑ i ∈ B.h, massiveEnergy m (S.k i)

theorem energy_nn (S : Slots I) (m : ℝ) : 0 ≤ B.energy S m :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sqrt_nonneg _)

theorem signed_momentum (S : Slots I) :
    (∑ i ∈ B.signs, Sum.elim S.k (fun j => -S.k j) i) = B.momentum S := by
  simp [momentum,signs,Finset.sum_disjSum,sub_eq_add_neg]

theorem signed_energy (S : Slots I) (m : ℝ) :
    (∑ i ∈ B.signs, massiveEnergy m (Sum.elim S.k (fun j => -S.k j) i)) = B.energy S m := by
  simp [energy,signs,Finset.sum_disjSum,massiveEnergy]

theorem threshold (S : Slots I) {m : ℝ} (hm : 0 < m)
    (hc : B.charge = 0) (hp : B.momentum S ≠ 0) :
    √(‖B.momentum S‖^2+4*m^2) ≤ B.energy S m := by
  have hb : 2 ≤ B.signs.card := by
    rw [signs,Finset.card_disjSum]
    rw [charge] at hc
    by_contra! h
    have hp₀ := Finset.card_eq_zero.mp (show B.p.card = 0 by omega)
    have hh₀ := Finset.card_eq_zero.mp (show B.h.card = 0 by omega)
    simp [momentum,hp₀,hh₀] at hp
  simpa only [signed_momentum,signed_energy] using blocked_pair_threshold B.signs
    (Sum.elim S.k (fun j => -S.k j)) hm.le hb

theorem cone (S : Slots I) (m : ℝ) : ‖B.momentum S‖ ≤ B.energy S m := by
  have h := blocked_energy_sum B.signs (Sum.elim S.k (fun j => -S.k j)) m
  rw [B.signed_momentum,B.signed_energy] at h
  exact (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans h

variable [DecidableEq I]

def occupied (d : Finset I) : Raw I := (B.p ∪ d,B.h ∪ d)

def split (s : Raw I) : Block I :=
  ⟨s.1 \ s.2,s.2 \ s.1,by
    intro i hi hh
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hh).1⟩

theorem disjoint_parts (s : Raw I) : (split s).allowed (s.1 ∩ s.2) := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hi
  simp [split,h₁,h₂]

theorem recover (s : Raw I) : (split s).occupied (s.1 ∩ s.2) = s := by
  apply Prod.ext <;> ext i <;> simp [occupied,split] <;> tauto

theorem split_occupied (d : Finset I) (h : B.allowed d) :
    split (B.occupied d) = B ∧ (B.occupied d).1 ∩ (B.occupied d).2 = d := by
  have hp : (B.p ∪ d) \ (B.h ∪ d) = B.p := by
    ext i
    have hs := B.exclusive i
    have hd := @h i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  have hh : (B.h ∪ d) \ (B.p ∪ d) = B.h := by
    ext i
    have hs := B.exclusive i
    have hd := @h i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  refine ⟨by simp [split,occupied,hp,hh],?_⟩
  ext i
  have hs := B.exclusive i
  simp only [occupied,Finset.mem_inter,Finset.mem_union]
  tauto

/-- The occupation basis is the direct sum over blocked signatures of
the allowed unblocked double-occupation configurations. -/
def decomposition : Raw I ≃ Σ B : Block I, {d : Finset I // B.allowed d} where
  toFun s := ⟨split s,s.1 ∩ s.2,disjoint_parts s⟩
  invFun u := u.1.occupied u.2.val
  left_inv := recover
  right_inv := by
    rintro ⟨B,d,h⟩
    obtain ⟨hp,hd⟩ := B.split_occupied d h
    have lift {a b : Block I} {d : {q // a.allowed q}} {e : {q // b.allowed q}}
        (h:a=b) (h':d.val=e.val) : (Sigma.mk a d : Σ B : Block I, {q // B.allowed q}) = Sigma.mk b e := by
      subst b
      congr 1; exact Subtype.ext h'
    exact lift hp hd

theorem create_preserves (s : Raw I) (i : I) (hp : i ∉ s.1) (hh : i ∉ s.2) :
    split (insert i s.1,insert i s.2) = split s ∧
    insert i s.1 ∩ insert i s.2 = toggle i (s.1 ∩ s.2) := by
  have h₁ : insert i s.1 \ insert i s.2 = s.1 \ s.2 := by
    ext j
    by_cases hj : j=i <;> simp [hj,hp]
  have h₂ : insert i s.2 \ insert i s.1 = s.2 \ s.1 := by
    ext j
    by_cases hj : j=i <;> simp [hj,hh]
  refine ⟨by simp only [split,h₁,h₂],?_⟩
  rw [toggle_empty _ _ (by simp [hp])]
  ext j
  simp only [Finset.mem_inter,Finset.mem_insert]
  tauto

def rawEnergy (S : Slots I) (m : ℝ) (s : Raw I) :=
  ∑ i ∈ s.1, massiveEnergy m (S.k i) + ∑ i ∈ s.2, massiveEnergy m (S.k i)

theorem occupied_free (S : Slots I) (m : ℝ) (d : Finset I) (h : B.allowed d) :
    rawEnergy S m (B.occupied d) =
      B.energy S m + 2 * ∑ i ∈ d, massiveEnergy m (S.k i) := by
  have hp : Disjoint B.p d := Finset.disjoint_left.mpr fun i hi hd => (h i hd).1 hi
  have hh : Disjoint B.h d := Finset.disjoint_left.mpr fun i hi hd => (h i hd).2 hi
  rw [rawEnergy, occupied, Finset.sum_union hp, Finset.sum_union hh, energy]
  ring

omit [DecidableEq I] in
def rows (N : Type) : Submodule ℂ (Pair I N) where
  carrier := {x | ∀ d, ¬ B.allowed d → ∀ n, x (d,n) = 0}
  add_mem' := fun hf hg d hd n => by
    rw [lp.coeFn_add,Pi.add_apply,hf _ hd,hg _ hd,zero_add]
  zero_mem' := by intros d _ n; rfl
  smul_mem' := fun _ _ hf d hd n => by
    rw [lp.coeFn_smul,Pi.smul_apply,hf _ hd,smul_zero]

omit [DecidableEq I] in
instance rows_complete : CompleteSpace (B.rows N) := by
  suffices h : IsClosed (B.rows N : Set (Pair I N)) from h.completeSpace_coe
  change IsClosed {x : Pair I N | ∀ d, ¬ B.allowed d → ∀ n, x (d,n) = 0}
  simp only [setOf_forall]
  apply isClosed_iInter
  intro d
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro n
  exact isClosed_eq ((continuous_apply _).comp lp.uniformContinuous_coe.continuous)
    continuous_const

end Block
end UV.RadFinish

import UV.PairPlaneMixedOperator

/-! Evaluate the square-free jets of the covariant square. The two ordered potential factors can carry distinct labels in either order. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def act (P : Modes n) (J : Family n) : Family n := fun S =>
  kinetic (J S) + ∑ i ∈ S, P i (J (S.erase i))

def seed (n : ℕ) : Family n := fun S => if S = ∅ then 1 else 0

def evolution (P : Modes n) : (j : ℕ) → (Fin (j+1) → ℝ) → Family n
  | 0, u => fun S => diffuse (u 0) (seed n S)
  | j+1, u =>
    let J := evolution P j (Fin.tail u)
    fun S => diffuse (u 0) (act P (act P J) S - laplace (J S))

def power (S : Finset (Fin n)) := S.val.toFinsupp

theorem power_support (S : Finset (Fin n)) : (power S).support = S := by
  simp [power]

theorem power_zero (S : Finset (Fin n)) : 0 = power S ↔ S = ∅ := by
  constructor
  · intro h
    rw [← power_support S,← h]
    rfl
  · rintro rfl
    simp [power]

theorem power_full (n : ℕ) : power (Finset.univ : Finset (Fin n)) = order n := by
  unfold power order UV.ChargedWord.degree
  apply congrArg Multiset.toFinsupp
  rw [Multiset.Nodup.ext Finset.univ.nodup
    (Multiset.coe_nodup.mpr (List.nodup_ofFn_ofInjective Function.injective_id))]
  intro i
  simp [List.mem_ofFn]

theorem power_erase {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    power S = Finsupp.single i 1 + power (S.erase i) := by
  have hs : S.val = {i} + (S.erase i).val := by
    have hh : Finset.cons i (S.erase i) (Finset.notMem_erase i S) = S := by
      rw [Finset.cons_eq_insert,Finset.insert_erase hi]
    have h := (congrArg Finset.val hh).symm
    rw [Finset.cons_val] at h
    simpa using h
  rw [power,hs,Multiset.toFinsupp_add,Multiset.toFinsupp_singleton]
  rfl

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

theorem power_X (S : Finset (Fin n)) (i : Fin n) (p : Poly n) :
    MvPolynomial.coeff (power S) (MvPolynomial.X i * p) =
      if i ∈ S then MvPolynomial.coeff (power (S.erase i)) p else 0 := by
  by_cases h : i ∈ S
  · rw [if_pos h,power_erase h,MvPolynomial.coeff_X_mul]
  · rw [if_neg h,MvPolynomial.coeff_X_mul',power_support,if_neg h]

end UV.PairPlane.Rooted

import UV.HeatLinkSoftDeterminant

/-! Incidence matrix calculus for the carrier momenta of a continuum
loop. Each column is determined by the previously used label set. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.Log
open Soft
local instance instMeasurableSpaceHeatLinkLogCyclic : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkLogCyclic : BorelSpace DiracMatrix := ⟨rfl⟩
variable {r : ℕ} {σ m v : ℝ}
abbrev J (r : ℕ) := Finset (Fin r)
abbrev Mat (r : ℕ) := SourceJetMatrix r
abbrev Coeff (r : ℕ) := J r → K → M

def lift (p : Q r) (F : Coeff r) (k : K) : Mat r :=
  fun T S => if S⊆T then F (T\S) (k+∑ j∈S,p j) else 0

def mul (p : Q r) (F G : Coeff r) (T : J r) (k : K) : M :=
  ∑ S∈T.powerset,F (T\S) (k+∑ j∈S,p j) * G S k

theorem lift_mul (p : Q r) (F G : Coeff r) (k : K) :
    lift p (mul p F G) k = lift p F k * lift p G k := by
  apply Matrix.ext
  intro T S
  rw [Matrix.mul_apply]
  by_cases h : S⊆T
  · let s := Finset.univ.filter (fun U : J r => S⊆U ∧ U⊆T)
    rw [←Finset.sum_subset (Finset.subset_univ s),lift,if_pos h,mul]
    · apply Finset.sum_bij (fun U _ => U∪S)
      · intro U hU
        have hu := Finset.mem_powerset.mp hU
        simp [s,Finset.union_subset_iff,h,show U⊆T from hu.trans Finset.sdiff_subset]
      · intro U hU V hV e
        have hu := Finset.mem_powerset.mp hU
        have hv := Finset.mem_powerset.mp hV
        ext i; have h1 : i ∈ U ∪ S ↔ i ∈ V ∪ S := by rw [e]
        grind
      · intro U hU
        have ⟨hu,ht⟩ := (Finset.mem_filter.mp hU).2
        exact ⟨U\S,Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff ht (Finset.Subset.refl S)),
          Finset.sdiff_union_of_subset hu⟩
      · intro U hU
        have hu := Finset.mem_powerset.mp hU
        have hd : Disjoint U S := Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hu hi)).2
        have ht := Finset.union_subset (hu.trans Finset.sdiff_subset) h
        rw [lift,lift,if_pos ht,if_pos Finset.subset_union_right,Finset.sum_union hd]
        have e₁ : (U∪S)\S=U := by ext i; grind
        have e₂ : T\(U∪S)=(T\S)\U := by ext i; grind
        rw [e₁,e₂,add_assoc,add_comm (∑ j∈S,p j)]
    · intro U _ hn
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and] at hn
      unfold lift
      split_ifs <;> simp_all only [zero_mul,mul_zero,not_true_eq_false,and_self]
  · rw [lift,if_neg h]
    symm; apply Finset.sum_eq_zero
    intro U _
    by_cases hu : S⊆U
    · simp [lift,show ¬U⊆T from fun ht => h (hu.trans ht)]
    · simp [lift,hu]

def source (v σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (T : J r) (k : K) :=
  (if T=∅ then (v:ℂ) • (1:M) else 0) + markedSourceHop σ u p T k

theorem source_lift (v : ℝ) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r) (k : K) :
    lift p (source v σ u p) k = markedSourceFree v σ p k + markedSourcePerturbation σ u p k := by
  apply Matrix.ext
  intro T S
  by_cases he : T=S
  · subst S
    simp [lift,source,markedSourceFree,markedSourcePerturbation,show ¬T⊂T from fun h => h.2 h.1,
      markedSourceHop,←spin_transform hσ,plusTransform]
  by_cases hs : S⊆T
  · have ht : S⊂T := Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩
    simp [lift,source,hs,he,ht,markedSourceFree,markedSourcePerturbation,Finset.sdiff_eq_empty_iff_subset,ht.2]
  · simp [lift,markedSourceFree,markedSourcePerturbation,hs,he,show ¬S⊂T from fun h => hs h.1]

theorem inverse_lift (hv : 0<v) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r) (k : K) :
    lift p (massJet v σ u p) k = Ring.inverse (lift p (source v σ u p) k) := by
  have hu : IsUnit (lift p (source v σ u p) k) := by
    rw [source_lift v hσ]
    exact (marked_source_inverse_unit hv σ u p k).2.1
  apply hu.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hu,←lift_mul]
  apply Matrix.ext
  intro T S
  rw [lift,Matrix.one_apply]
  split_ifs with hs he he
  · subst S
    simp [mul,source,empty_jet hv hσ,markedSourceHop,←spin_transform hσ,plusTransform,
      propagator,Matrix.nonsing_inv_eq_ringInverse]
    simpa [←spin_transform hσ,plusTransform] using Ring.mul_inverse_cancel _ (free_symbol_isUnit hv σ (k+∑ j∈T,p j))
  · have hne : T\S≠∅ := (Finset.sdiff_nonempty.mpr (fun h => he (Finset.Subset.antisymm h hs))).ne_empty
    have hh := massJet_equation u p hv hσ (T\S) (k+∑ j∈S,p j)
    rw [if_neg hne] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro U hU
    have hh' : (T\S)\U=∅ ↔ T\S=U := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm h (Finset.mem_powerset.mp hU),fun h => h.le⟩
    simp only [massEntry,source,hh']
  · subst S; exact (hs (Finset.Subset.refl _)).elim
  · rfl

end UV.HeatLinkMarks.Log

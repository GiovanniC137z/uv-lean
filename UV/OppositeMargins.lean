import UV.MixedEquivalence
import UV.AngularDurations

/-! Strict inequalities permit simultaneous slack in both duration powers and in the radial power. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

def Conditions (P α β : ℝ) :=
  (P+3)/8 < α+β ∧ 1/2 < α+β ∧ P<5+8*α ∧ P/2<4*α+β

def Test (P α β : ℝ) :=
  max 1 ((P+3)/8) < α+β ∧ P<5+8*min α β ∧ P/2<min (4*α+β) (α+4*β)

theorem margins (ha : 0<α) (h : Conditions P α β) :
    ∃ l k : ℝ, 0<l ∧ l<α ∧ 0<k ∧ k<1 ∧ 1/2+2*k < α-l+β ∧ -1 < 8*l+4*k-P := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  have hh : max 0 ((P-8*α-1)/4) <
      min 1 (min ((α+β-1/2)/2) ((8*(α+β)-P-3)/12)) := by
    simp only [max_lt_iff,lt_min_iff]
    repeat' constructor
    all_goals linarith
  obtain ⟨k,hk,hk'⟩ := exists_between hh
  simp only [max_lt_iff,lt_min_iff] at hk hk'
  have hl : max 0 ((P-4*k-1)/8) < min α (α+β-1/2-2*k) := by
    simp only [max_lt_iff,lt_min_iff]
    have h₇ := hk.2
    rcases hk' with ⟨_,h₅,h₆⟩
    repeat' constructor
    all_goals linarith
  obtain ⟨l,hl,hl'⟩ := exists_between hl
  simp only [max_lt_iff,lt_min_iff] at hl hl'
  exact ⟨l,k,hl.1,hl'.1,hk.1,hk'.1,by linarith [hl'.2],by linarith [hl.2]⟩

theorem test_iff : Test P α β ↔
    max 1 ((P+3)/8) < α+β ∧ Conditions P α β ∧ Conditions P β α := by
  simp only [Test,Conditions,max_lt_iff,lt_min_iff]
  rcases le_total α β with h|h
  · rw [min_eq_left h]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩
      grind
    rintro ⟨⟨h₁,h₂⟩,⟨_,_,h₃,h₄⟩,_,_,_,h₅⟩
    grind
  rw [min_eq_right h]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩
    grind
  rintro ⟨⟨h₁,h₂⟩,⟨_,_,_,h₄⟩,_,_,h₃,h₅⟩
  grind

end UV.OppositeShifts

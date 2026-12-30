import UV.OppositeEndpoint

/-! All starting integers, including the two exceptional indices. Decompose the actual trace before integrating durations. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

variable (S : NormalWordSpectra) {m : ℤ}

def full (p q : ℝ) (m : ℤ) (w : Fin 2 → ℝ) := ∑' i : ℤ,edge S p q i (i+m) w

def cost (p q : ℝ) (m : ℤ) (d : ℝ) (ρ : (Fin 2 → ℝ) → ℝ≥0∞) :=
  ∫⁻ w in box 1 d, full S p q m w * ρ w

theorem label (i m : ℤ) :
    (fun k : Fin 2 => i+![0,m] k) = ![i,i+m] := by
  funext k
  fin_cases k <;> simp

theorem split_index (hm : m≠0) (p q : ℝ) (w : Fin 2 → ℝ) (i : ℤ) :
    edge S p q i (i+m) w = contribution S ![p,q] ![0,m] w i +
      (if i = -m then edge S p q (-m) 0 w else 0) +
      (if i = 0 then edge S p q 0 m w else 0) := by
  have e : (∀ k : Fin (1+1), i+![0,m] k ≠ 0) ↔ i≠0 ∧ i≠-m := by
    change (∀ k : Fin 2,i+![0,m] k ≠ 0) ↔ _
    rw [Fin.forall_fin_two]
    change (i+0≠0 ∧ i+m≠0) ↔ _
    omega
  rw [contribution]
  rcases eq_or_ne i 0 with rfl|h
  · simp [hm]
  rcases eq_or_ne i (-m) with rfl|h'
  · simp [e,hm]
  rw [if_pos (e.mpr ⟨h,h'⟩),if_neg h',if_neg h,add_zero,add_zero,label,edge_literal]

theorem split_full (hm : m≠0) (p q : ℝ) (w : Fin 2 → ℝ) :
    full S p q m w = allCharged S ![p,q] ![0,m] w +
      edge S p q (-m) 0 w + edge S p q 0 m w := by
  unfold full
  simp_rw [split_index S hm p q w]
  rw [ENNReal.tsum_add,ENNReal.tsum_add,tsum_ite_eq,tsum_ite_eq]
  rfl

theorem full_meas (p q : ℝ) (m : ℤ) : Measurable (full S p q m) :=
  Measurable.ennreal_tsum fun i => edge_meas S p q i (i+m)

theorem costs (hm : m≠0) (p q α β d : ℝ) :
    mass d (full S p q m) α β =
      DurationCorner.price S ![p,q] ![0,m] (power ![α,β]) d +
      mass d (edge S p q (-m) 0) α β + mass d (edge S q p m 0) β α := by
  rw [←reverse_mass S p q α β d m]
  unfold mass DurationCorner.price
  simp_rw [split_full S hm,add_mul]
  have h (i j : ℤ) : Measurable (fun w : Fin (1+1) → ℝ => edge S p q i j w*power ![α,β] w) :=
    (edge_meas S p q i j).mul (power_meas _)
  rw [lintegral_add_right _ (h 0 m), lintegral_add_right _ (h (-m) 0)]

end UV.OppositeShifts

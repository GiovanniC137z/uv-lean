import UV.PairDiracRepairWeight
import UV.ContinueOrderedTorusMarks

/-! Uniform bounds on kinetic contacts with their two transported factors at different momenta. Each spatial polarization is a unit vector in the fixed plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace ENNReal
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

theorem shift_ratio (x y : K) :
    Real.sqrt (bracket x) ≤ (2+‖x-y‖)*Real.sqrt (bracket y) := by
  have hh : bracket x ≤ (2+‖x-y‖)*bracket y := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    nlinarith [one_bracket y,bracket_le x,norm_bracket y,
      mul_le_mul_of_nonneg_left (one_bracket y) (norm_nonneg (x-y))]
  refine (Real.sqrt_le_sqrt hh).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg (x-y)]⟩) (sqrt_nonneg _)

abbrev Directions (n : ℕ) := Fin n → UnitVector Spatial

def mark {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K → E) {n : ℕ} (u : Directions n) (k : K) : E :=
  iteratedFDeriv ℝ n f k (fun j => (u j).val)

theorem mark_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K → E) {n : ℕ} (u : Directions n) (k : K) :
    ‖mark f u k‖ ≤ ‖iteratedFDeriv ℝ n f k‖ := by
  have h := (iteratedFDeriv ℝ n f k).le_opNorm (fun j => (u j).val)
  have hu (j : Fin n) : ‖(u j).val‖ = 1 := (u j).property
  simpa only [hu,Finset.prod_const_one,mul_one,mark] using h

abbrev lmark (m τ : ℝ) {n : ℕ} (u : Directions n) := mark (repairKineticRoot m τ) u

theorem root_mark {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions n) (k : K),
      ‖lmark m τ u k‖ ≤ C*Real.sqrt (bracket k) ∧
      (0<n → ‖lmark m τ u k‖*Real.sqrt (bracket k) ≤ C) := by
  obtain ⟨C,hC,he⟩ := symbol_order hm hτ n
  refine ⟨C,hC,fun u k => ?_⟩
  have hk := one_bracket k
  have hb := zero_lt_one.trans_le hk
  have h := (mul_le_mul_of_nonneg_right (mark_norm (repairKineticRoot m τ) u k)
    (pow_nonneg hb.le n)).trans (he k)
  refine ⟨(le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hk)).trans h,fun hn => ?_⟩
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hb)
  rw [mul_assoc,←sq,Real.sq_sqrt hb.le]
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hk hn.ne') (norm_nonneg _)).trans h

theorem pair_right {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (i j : ℕ) (hj : 0<j) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions i) (v : Directions j) (x y : K),
    ‖lmark m τ u x‖ * ‖lmark m τ v y‖ ≤ C*(2+‖x-y‖) := by
  obtain ⟨B,hB,hu⟩ := root_mark hm hτ i
  obtain ⟨D,hD,hv⟩ := root_mark hm hτ j
  refine ⟨B*D,by positivity,fun u v x y => ?_⟩
  have he := (hu u x).1.trans (mul_le_mul_of_nonneg_left (shift_ratio x y) hB.le)
  calc
    _ ≤ B*((2+‖x-y‖)*Real.sqrt (bracket y))*‖lmark m τ v y‖ :=
      mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = B*(‖lmark m τ v y‖*Real.sqrt (bracket y))*(2+‖x-y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hv v y).2 hj) hB.le) (by positivity)

theorem kinetic_contact {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (i j : ℕ) (hij : 0<i+j) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions i) (v : Directions j) (x y k : K),
    ‖lmark m τ u (k+x)‖ * ‖lmark m τ v (k+y)‖ ≤ C*(2+‖x-y‖) := by
  by_cases hj : 0<j
  · obtain ⟨C,hC,h⟩ := pair_right hm hτ i j hj
    exact ⟨C,hC,fun u v x y k => by simpa only [add_sub_add_left_eq_sub] using h u v (k+x) (k+y)⟩
  obtain ⟨C,hC,h⟩ := pair_right hm hτ j i (by omega)
  refine ⟨C,hC,fun u v x y k => ?_⟩
  rw [mul_comm,norm_sub_rev]
  simpa only [add_sub_add_left_eq_sub] using h v u (k+y) (k+x)

end UV.FixedShell

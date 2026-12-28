import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Independent photon variables. All the rearrangements here are Tonelli statements, including the intermediate steps before any integrated estimate has been proved. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

open MeasureTheory.Measure

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

abbrev tuples (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n=>μ)

theorem factors_m (f : Fin n→X→ℝ≥0∞) (h : ∀ i,Measurable (f i)) :
    Measurable (fun z : Fin n→X=>∏ i,f i (z i)) :=
  Finset.measurable_prod _ fun i _=>(h i).comp (measurable_pi_apply i)

theorem independent (μ : Measure X) [SigmaFinite μ] (f : Fin n→X→ℝ≥0∞)
    (h : ∀ i,Measurable (f i)) :
    (∫⁻ z,∏ i,f i (z i) ∂tuples μ n) = ∏ i,∫⁻ x,f i x ∂μ := by
  induction n with
  | zero => simp [tuples,Measure.pi_empty_univ]
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    have m:=factors_m g (fun i=>h i.succ)
    have a := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) 0).symm
    calc
      _ = ∫⁻ u,f 0 u.1*(∏ i,g i (u.2 i)) ∂μ.prod (tuples μ n) := by
        unfold tuples
        rw [←a.map_eq,lintegral_map (factors_m f h) a.measurable]
        apply lintegral_congr
        intro z
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
          Fin.cons_zero]
        rfl
      _ = _ := by
        rw [lintegral_prod_mul (h 0).aemeasurable m.aemeasurable,ih g (fun i=>h _),Fin.prod_univ_succ]

theorem square_control {a b c : ℝ≥0∞} (h : a^2 ≤ b*c) : a ≤ b+c := by
  rcases le_total b c with p|p
  · have j : a ≤ c := by
      apply le_of_pow_le_pow_left₀ (by simp : (0:ℝ≥0∞)≤c) (by decide : 2≠0)
      rw [sq c]
      exact h.trans (mul_le_mul_left' p c)
    exact j.trans (le_add_of_nonneg_left (by simp))
  · have j : a ≤ b := by
      apply le_of_pow_le_pow_left₀ (by simp : (0:ℝ≥0∞)≤b) (by decide : 2≠0)
      rw [sq b]
      exact h.trans (mul_le_mul_right' p b)
    exact j.trans (le_add_of_nonneg_right (by simp))

end Product

end UV.OpticalMoment

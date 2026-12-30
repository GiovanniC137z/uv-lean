import UV.TemporalShiftSign
import UV.FurtherTemporalAnalytic
import Mathlib.Analysis.NormedSpace.Connected

/-! The complement of the two finite pole sets is connected. The true shifted trace is holomorphic on this domain. -/

noncomputable section
open Complex Filter Matrix Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Elementwise
namespace UV.TemporalResidues
variable {d : ℕ} {S : Type*} {ν : ℝ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ


def poles (e : Fin d → ℝ) (ν : ℝ) :=
  Set.range (fun i => -(e i:ℂ)) ∪ Set.range (fun i => -(e i:ℂ)-I*ν)

theorem outside {e : Fin d → ℝ} {z : ℂ} :
    z ∈ (poles e ν)ᶜ ↔ (∀ i,z+e i≠0) ∧ (∀ i,z+I*ν+e i≠0) := by
  simp only [poles,mem_compl_iff,mem_union,mem_range,not_or,not_exists]
  apply and_congr
  · apply forall_congr'
    intro i
    rw [ne_eq,eq_comm,←add_eq_zero_iff_eq_neg]
  · apply forall_congr'
    intro i
    rw [ne_eq,eq_comm,eq_sub_iff_add_eq,←add_eq_zero_iff_eq_neg]

theorem finite_poles (e : Fin d → ℝ) (ν : ℝ) : (poles e ν).Finite :=
  (finite_range _).union (finite_range _)

theorem accessible (e : Fin d → ℝ) (ν : ℝ) : IsPreconnected (poles e ν)ᶜ :=
  ((finite_poles e ν).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex];norm_num)).isConnected.isPreconnected

open private temporalTrace_analyticAt from UV.FurtherTemporalAnalytic

theorem analytic (e : Fin d → ℝ) (C Q : Mat) (ν : ℝ) :
    AnalyticOnNhd ℂ (shifted e C Q ν) (poles e ν)ᶜ := by
  intro z hz
  obtain ⟨h1,h2⟩ := outside.mp hz
  have hr {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (hn : ∀ i,f z+e i≠0) :
      AnalyticAt ℂ (fun w => temporalDiagonalResolvent e (f w)) z := by
    refine analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr fun j => ?_)
    simp only [temporalDiagonalResolvent,diagonal_apply]
    by_cases h : i=j
    · subst j
      simpa only [if_true] using
        (hf.add (analyticAt_const (v:=(e i:ℂ)))).inv (hn i)
    · simp only [if_neg h]
      exact analyticAt_const
  have ha := hr (f:=fun w => w) analyticAt_id h1
  have hb := hr (f:=fun w => w+I*ν) (analyticAt_id.add analyticAt_const) h2
  exact (temporalTrace_analyticAt (matrix_mul_analyticAt ha analyticAt_const)).sub
    (temporalTrace_analyticAt (matrix_mul_analyticAt (matrix_mul_analyticAt
      (matrix_mul_analyticAt ha analyticAt_const) hb) analyticAt_const))

end UV.TemporalResidues

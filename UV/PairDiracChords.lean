import UV.PairDiracRoute

/-! A single photon majorant for all external transfers. Tree
factors use their uniform bound, while every free chord retains
the full rank-four shell square. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open MeasureTheory.Measure
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ} {A : E → Fin n → ℝ}
    {δ : Type} [Fintype δ] (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) {L : ℝ}
    (R : WilsonIncidenceBasis A)

def chordMajorant (L C : ℝ) (z : Chords R) :=
  (2*C)^Fintype.card E * ∏ c,edge T L (z c)

def lines (L : ℝ) (a b : E → Direction) (W : E → OSFourSpace → ℂ)
    (q : E → OSFourSpace) := ∏ e,W e (q e)*link T L (a e) (b e) (q e)

theorem all_edges (L : ℝ) (b : Fin n → OSFourSpace) (z : Chords R) :
    (∏ e,edge T L (R.flow b z e))≤∏ c,edge T L (z c) := by
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun e => e∈R.tree)]
  have he (c : R.Chord) : edge T L (R.flow b z c)=edge T L (z c) := by rw [R.chord_flow]
  have hc : (∏ c : R.Chord,edge T L (R.flow b z c))=∏ c,edge T L (z c) :=
    Finset.prod_congr rfl fun c _ => he c
  rw [hc]
  apply mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => (edge_bound _ _ _).1)
  exact Finset.prod_le_one (fun _ _ => (edge_bound _ _ _).1) (fun _ _ => (edge_bound _ _ _).2)

theorem route_bound (a b : E → Direction) {W : E → OSFourSpace → ℂ}
    {C : ℝ} (hC : 0≤C) (hw : ∀ e q,‖W e q‖≤C) (L : ℝ)
    (d : Fin n → OSFourSpace) (z : Chords R) :
    ‖lines T L a b W (R.flow d z)‖≤chordMajorant T R L C z := by
  rw [lines,norm_prod]
  apply le_trans (b:=∏ e,2*C*edge T L (R.flow d z e))
  · apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro e _
    rw [norm_mul,mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul (hw _ _) (link_bound _ _ _ _ _) (norm_nonneg _) hC
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,chordMajorant]
  exact mul_le_mul_of_nonneg_left (all_edges T R L d z) (by positivity)

theorem chord_majorant_int (hL : 0<L) (C : ℝ) :
    Integrable (chordMajorant T R L C) (freeMeasure R) :=
  (chord_int R T hL).const_mul _

omit [DecidableEq E] in
theorem lines_meas (a b : E → Direction) {W : E → OSFourSpace → ℂ}
    (hw : ∀ e,Measurable (W e)) (L : ℝ) : Measurable (lines T L a b W) :=
  Finset.measurable_prod _ fun e _ => ((hw e).comp (measurable_pi_apply e)).mul
    ((link_meas _ _ _ _).comp (measurable_pi_apply e))

theorem lines_int (a b : E → Direction) {W : E → OSFourSpace → ℂ} (hL : 0<L)
    {C : ℝ} (hC : 0≤C) (hw : ∀ e q,‖W e q‖≤C) (hm : ∀ e,Measurable (W e))
    (d : Fin n → OSFourSpace) :
    Integrable (fun z => lines T L a b W (R.flow d z)) (freeMeasure R) :=
  (chord_majorant_int T R hL C).mono'
    ((lines_meas T a b hm L).comp (routes_meas R d)).aestronglyMeasurable
    (ae_of_all _ (route_bound T R a b hC hw L d))

end UV.PairPlane.Diagonal

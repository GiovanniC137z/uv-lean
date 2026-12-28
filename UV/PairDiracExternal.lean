import UV.PairDiracGraph
import UV.PairDiracCancel

/-! The exact product of the Maxwell lines and gains from each
charged vertex. The amplitudes here omit only fixed scalar coupling
constants. Each source test carries the same rank-four shell factor. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E X Ω δ : Type} [Fintype E] [DecidableEq E] [Fintype X] [Fintype δ] {n : ℕ}
    {A : E → Fin n → ℝ} (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)
    (R : WilsonIncidenceBasis A) (a b : E → Direction)
    [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {F : Data (Leg E X) → Ω → ℂ} {L : ℝ}

def probes (L : ℝ) (x : Data X) := ∏ i,shell T L (transfers x i)
def density (L : ℝ) (F : Data (Leg E X) → Ω → ℂ) (c : Leg E X → Bool)
    (P : OSFourSpace → ℝ) (x : Data X) (d : Fin n → OSFourSpace) (z : Chords R × Ω) :=
  let q := R.flow d z.1
  let y := sockets a b x q
  probes T L x * ((∏ l,((gain (c l) (lengthAt y l)):ℂ)) *
    ((∏ e,(P (q e):ℂ)*link T L (a e) (b e) (q e))*F y z.2))

omit [MeasurableSpace Ω] in
theorem collect_lines (x : Data X) (c : Leg E X → Bool) (P : OSFourSpace → ℝ)
    (d : Fin n → OSFourSpace) :
    density T R a b L F c P x d =
      fun z => (probes T L x*outside c x)*graph T R a b L F (residual c P) x d z := by
  funext z
  simp only [density,←Complex.ofReal_prod,collect_gains,graph,sew,lines,residual]
  simp only [Complex.ofReal_mul,Complex.ofReal_prod,Finset.prod_mul_distrib]
  ring

theorem open_graph (hL : 0<L) (h : Bound ν F) (c : Leg E X → Bool)
    {P : OSFourSpace → ℝ} {C : ℝ} (hir : IRBound P C) (x : Data X) (d : Fin n → OSFourSpace) :
    Integrable (density T R a b L F c P x d) ((freeMeasure R).prod ν) := by
  rw [collect_lines]
  exact (graph_bound T R a b hL h hir.2.1 (residual_bound c hir)
    (residual_meas c hir) x d).const_mul _

omit [MeasurableSpace Ω] in
theorem closed_formula (x : Data X) (d : Fin n → OSFourSpace) :
    density T R a b L F (fun _ => true) maxwell x d =
      fun z => (probes T L x * ↑(∏ i,lengthAt x i))*
        graph T R a b L F (fun _ _ => 1) x d z := by
  rw [collect_lines]
  simp only [graph,sew,cancel_all,outside,gain,if_true]

theorem closed_graph (hL : 0<L) (h : Bound ν F) (x : Data X) (d : Fin n → OSFourSpace) :
    Integrable (density T R a b L F (fun _ => true) maxwell x d) ((freeMeasure R).prod ν) := by
  rw [closed_formula]
  exact (graph_bound T R a b (W:=fun _ _ => 1) hL h zero_le_one
    (fun _ _ => le_of_eq norm_one) (fun _ => measurable_const) x d).const_mul _

end UV.PairPlane.Diagonal

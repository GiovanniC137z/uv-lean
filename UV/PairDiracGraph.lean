import UV.PairDiracData
import UV.PairDiracChords
import UV.PairDiracSew

/-! The complete charged densities are integrated jointly with
all independent photons. A proper graph has an almost-everywhere
regular limit of its internal directions, even at exceptional
external data. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

theorem local_prod_continuousAt {Z : Type} [TopologicalSpace Z] {y : Z}
    {E : Type} (U : Finset E) {f : E → Z → ℂ}
    (h : ∀ e∈U,ContinuousAt (f e) y) : ContinuousAt (fun r => ∏ e∈U,f e r) y := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact continuousAt_const
  | @insert e S he ih =>
    simp only [Finset.prod_insert he]
    exact (h e (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem local_product {E : Type} (U : Finset E) {f : E → ℝ → ℂ}
    (h : ∀ e∈U,ContinuousAt (f e) 0) : ContinuousAt (fun r => ∏ e∈U,f e r) 0 :=
  local_prod_continuousAt (y:=0) U h

variable {E X Ω δ : Type} [Fintype E] [DecidableEq E] [Fintype δ] {n : ℕ}
    {A : E → Fin n → ℝ} (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)
    (R : WilsonIncidenceBasis A) (a b : E → Direction)
    [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {F : Data (Leg E X) → Ω → ℂ} {L : ℝ}

def graph (L : ℝ) (F : Data (Leg E X) → Ω → ℂ) (W : E → OSFourSpace → ℂ)
    (x : Data X) (d : Fin n → OSFourSpace) :=
  sew F (fun z => sockets a b x (R.flow d z)) (fun z => lines T L a b W (R.flow d z))

theorem graph_bound (hL : 0<L) (h : Bound ν F)
    {W : E → OSFourSpace → ℂ} {C : ℝ} (hC : 0≤C) (hw : ∀ e q,‖W e q‖≤C)
    (hm : ∀ e,Measurable (W e)) (x : Data X) (d : Fin n → OSFourSpace) :
    Integrable (graph T R a b L F W x d) ((freeMeasure R).prod ν) :=
  sew_int h ((sockets_meas a b x).comp (routes_meas R d))
    ((lines_meas T a b hm L).comp (routes_meas R d))
    (lines_int T R a b hL hC hw hm d)

theorem graph_continuousAt {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] {y : Z}
    (hL : 0<L) (h : Bound ν F) (hc : Limit ν F)
    (hg : ProperGraph A) {x : Z → Data X} (hx : ContinuousAt x y)
    {d : Z → Fin n → OSFourSpace} (hd : Continuous d) :
    ContinuousAt (fun r => ∫ p,graph T R a b L F (fun _ _ => 1) (x r) (d r) p
      ∂(freeMeasure R).prod ν) y := by
  let W := fun (_ : E) (_ : OSFourSpace) => (1:ℂ)
  have hm (e) : Measurable (W e) := measurable_const
  have hw (e q) : ‖W e q‖≤1 := le_of_eq norm_one
  refine sew_continuousAt h hc
    (g:=fun r z => sockets a b (x r) (R.flow (d r) z))
    (P:=fun r z => lines T L a b W (R.flow (d r) z))
    (fun r => (sockets_meas a b _).comp (routes_meas R _))
    (fun r => (lines_meas T a b hm L).comp (routes_meas R _))
    (chord_majorant_int T R hL 1)
    (fun r => route_bound T R a b zero_le_one hw L (d r)) ?_ ?_
  · filter_upwards [nonzero_route R hg (d y)] with z hz
    exact sockets_continuousAt a b hx (routes_continuous R hd z).continuousAt hz
  filter_upwards [nonzero_route R hg (d y)] with z hz
  unfold lines
  refine local_prod_continuousAt Finset.univ
    (f:=fun e r => W e (R.flow (d r) z e)*link T L (a e) (b e) (R.flow (d r) z e))
    (fun e _ => continuousAt_const.mul ?_)
  exact (link_cont T L (a e) (b e) (hz e)).comp
    (f:=fun r => R.flow (d r) z e) (continuousAt_pi.mp (routes_continuous R hd z).continuousAt e)

theorem graph_limit (hL : 0<L) (h : Bound ν F) (hc : Limit ν F)
    (hg : ProperGraph A) {x : ℝ → Data X} (hx : ContinuousAt x 0)
    {d : ℝ → Fin n → OSFourSpace} (hd : Continuous d) :
    ContinuousAt (fun r => ∫ p,graph T R a b L F (fun _ _ => 1) (x r) (d r) p
      ∂(freeMeasure R).prod ν) 0 :=
  graph_continuousAt (y:=0) T R a b hL h hc hg hx hd

end UV.PairPlane.Diagonal

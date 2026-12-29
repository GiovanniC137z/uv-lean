import UV.OpticalEndpointInfiniteFlow
import UV.OpticalEndpointInfiniteAuxiliary

/-! Factorization of the auxiliary weight. All physical spatial momenta obey the original incidence equations after removal of the single grounded constraint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open UV.CommonSink UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} {A : E → Fin n → ℝ}
variable (G : CTPacketGraph E n) [Fintype E] [DecidableEq E] (R : WilsonIncidenceBasis G.Row)

def line (h : ℝ) (i : E) (p : Spatial) :=
  price h (G.openEnd (G.src i)) (G.openEnd (G.dst i)) ‖p‖

omit [Fintype E] [DecidableEq E] in
theorem line_nn (h : ℝ) (i : E) (p : Spatial) : 0≤line G h i p :=
  price_nn h _ _ (norm_nonneg _)

omit [Fintype E] [DecidableEq E] in
theorem line_m (h : ℝ) (i : E) : Measurable (line G h i) :=
  (price_m h _ _).comp measurable_id.norm

def routed (h : ℝ) (b : Fin n→Spatial) (z : SpatialChart R) :=
  ∏ i, line G h i (flow R b z i)

def dummy (b : Fin n→ℝ) (x : Dummy R) :=
  ∏ i, aux (R.flow (induce b) (induce x) i 0)

theorem dummy_pos (b : Fin n→ℝ) (x : Dummy R) : 0<dummy G R b x :=
  Finset.prod_pos fun _ _=>aux_pos _

theorem split_weight (h : ℝ) (b : Fin n→OSFourSpace) (x : Chart R) :
    G.weight R (through h) b x=
      ((dummy G R (fun j=>b j 0) (fun j=>x j 0) *
        routed G R h (space ∘ b) (space ∘ x)):ℝ) := by
  unfold CTPacketGraph.weight dummy routed
  rw [←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold through line
  rw [flow_time,flow_space]

theorem spatial_balance (b : Fin n→Spatial) (z : SpatialChart R) (j : Fin n) :
    ∑ i,G.Row i j • flow R b z i=b j := by
  ext k
  have e:=congrFun (R.balance (inject b) (inject z) k.succ) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,inject,pack_succ] at e
  change (EuclideanSpace.proj k : Spatial →L[ℝ] ℝ) (∑ i,G.Row i j • flow R b z i)=_
  rw [map_sum,←e]
  apply Finset.sum_congr rfl
  intro i _
  simp [flow,space,ordered_photon_chart_space,mul_comm]

end ContinuousLoop

end UV.OpticalMoment

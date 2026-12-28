import UV.ZeroBoxLift

/-! Joint rounding on the marked and chord coordinates preserves every continuous frequency and lands on the correct spatial lattice. The displacement estimate includes the auxiliary edges. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

theorem cell_grid (d : ℝ) (x : G.Free R) (i : G.Aug) :
    Grid d (point (G.liftFlow R (cell G R d x) i)) := by
  cases i with
  | inr j => exact grid_sample d (x.1 j)
  | inl e =>
    apply flow_grid G R _ (z:=sample d ∘ x.2) (b:=G.injection (sample d ∘ x.1))
      (fun j => grid_sample d (x.2 j))
    intro j
    by_cases hj : j∈G.marked
    · simp only [injection,dif_pos hj,Function.comp_apply]
      exact grid_sample _ _
    · simp only [injection,dif_neg hj,show point 0=0 from map_zero spaceProjection]
      exact grid_zero _

theorem cell_time (d : ℝ) (x : G.Free R) (i : G.Aug) :
    G.liftFlow R (cell G R d x) i 0 = G.liftFlow R x i 0 := by
  cases i with
  | inr j => exact sample_time d (x.1 j)
  | inl e =>
    have ht (j : Fin n) :
        G.injection (sample d ∘ x.1) j 0 = G.injection x.1 j 0 := by
      by_cases hj : j∈G.marked
      · simp only [injection,dif_pos hj,Function.comp_apply,sample_time]
      · simp only [injection,dif_neg hj]
    simp only [liftFlow,cell,Sum.elim_inl,time_same]
    by_cases he : e ∈ R.tree
    · simp only [WilsonIncidenceBasis.flow,dif_pos he,WilsonIncidenceBasis.onTree_component,ht]
    · simp only [WilsonIncidenceBasis.flow,dif_neg he]

variable (D : WilsonIncidenceBasis G.augmented.Row)

def freeMap (i : G.Aug) : G.Free R →L[ℝ] Spatial :=
  spaceProjection.toContinuousLinearMap.comp (liftLine G R D i)

def freeCost := 4 * ∑ i, ‖freeMap G R D i‖

theorem cell_shift {d : ℝ} (hd : 0<d) (x : G.Free R) (i : G.Aug) :
    ‖point (G.liftFlow R (cell G R d x) i)-point (G.liftFlow R x i)‖ ≤ freeCost G R D*d := by
  simp only [←lift_eq G R D]
  let L := freeMap G R D i
  change ‖L (cell G R d x)-L x‖ ≤ _
  rw [←map_sub]
  refine (L.le_opNorm _).trans ?_
  have he : ‖L‖ ≤ ∑ i,‖freeMap G R D i‖ :=
    Finset.single_le_sum (f:=fun i => ‖freeMap G R D i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  exact (mul_le_mul he (free_shift G R hd x) (norm_nonneg _) (by positivity)).trans_eq
    (by unfold freeCost;ring)

theorem cell_weight {a d : ℝ} (hd : 0<d) (hd' : d≤1) (ha : 0<a)
    (x : G.Free R) (i : G.Aug) (hi : point (G.liftFlow R x i) ≠ 0) :
    ctEnvelope 2 a (G.liftFlow R (cell G R d x) i) ≤
      factor (freeCost G R D) a*ctEnvelope 2 a (G.liftFlow R x i) := by
  simp only [ctEnvelope,ordered_photon_chart_time,cell_time]
  exact near_weight hd hd' ha (by unfold freeCost;positivity)
    (cell_grid G R d x i) hi (cell_shift G R D hd x i) _

end UV.BoxLimit
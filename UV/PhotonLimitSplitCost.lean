import UV.PhotonLimitSplitBank

/-! Countable Parseval comparison at full resolution. The cut chart is an isometry on each finite combination of admissible currents. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join

theorem regroup {A B:Type} {p q:A × B→ℝ} {r:ℝ}
    (h:HasSum p r) (b:∀ i,0≤p i) (d:∀ i,0≤q i)
    (a:∀ i,HasSum (fun j=>q (i,j)) (∑' j,p (i,j))):HasSum q r:=by
  have s:Summable q:=(summable_prod_of_nonneg d).mpr
    ⟨fun i=>(a i).summable,((summable_prod_of_nonneg b).mp h.summable).2.congr
      (fun i=>(a i).tsum_eq.symm)⟩
  apply s.hasSum_iff.mpr
  rw [←h.tsum_eq,s.tsum_prod,h.summable.tsum_prod]
  exact tsum_congr fun i=>(a i).tsum_eq

variable {R:ℝ} {hr:0<R} {c:ℝ} {v:Deck} {u:Input}

theorem Fits.spread_sum (a:Fits hr c v u):HasSum (spread v) (‖u‖^2):=by
  have h:HasSum (fun i=>coord v root i^2) (‖u‖^2):=
    (slot_sum u).congr_fun (fun i=>by rw [a.old])
  apply regroup h (fun _=>sq_nonneg _) (spread_nn v)
  intro k
  have j:=((summable_prod_of_nonneg (fun i=>sq_nonneg (coord v root i))).mp h.summable).1 k
  apply regroup j.hasSum (fun _=>sq_nonneg _) (fun i=>spread_nn v (k,i))
  intro l
  change HasSum _ (∑' i,⟪clockBasis i,root (v k l)⟫^2)
  rw [(clock_sum _).tsum_eq]
  exact a.port k l

theorem Fits.panel_cost (a:Fits hr c v u):
    Tendsto (fun n=>SlabPhoton.cost (trunc n) (coord v hub)+
      SlabPhoton.cost (trunc n) (coord v lhs)+SlabPhoton.cost (trunc n) (coord v rhs))
    atTop (𝓝 (‖u‖^2)):=by
  simpa only [Function.comp_def,spread,SlabPhoton.cost,Finset.sum_add_distrib] using
    a.spread_sum.comp trunc_limit

end Join
end UV.PhotonLimit

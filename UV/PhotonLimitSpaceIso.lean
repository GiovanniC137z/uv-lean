import UV.PhotonLimitSpacePair

/-! Removal of the finite panel in the transverse rotation. All finite-free-variance probes transform by a real isometry. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Space
variable {R:ℝ} (hr:0<R) (y:Spatial) {n:ℕ}

variable (K:Mode→ℂ) (h:∀ k,‖K k‖=1)

theorem rotate_bound (u:Input) (h:∀ k,‖K k‖=1):
    HasSum (fun i=>rotate K u i^2) (‖u‖^2):=by
  have p:Summable (fun i=>rotate K u i^2):=by
    refine summable_of_sum_le (fun _=>sq_nonneg _) (c:=‖u‖^2) ?_
    intro s
    obtain ⟨n,l⟩:=(trunc_limit.eventually (eventually_ge_atTop s)).exists
    apply (Finset.sum_le_sum_of_subset_of_nonneg l (fun _ _ _=>sq_nonneg _)).trans
    rw [show ∑ i∈trunc n,(rotate K u i)^2=SlabPhoton.cost (trunc n) u from
      rotate_cost K (panels n) u h]
    exact ((slot_sum u).summable.sum_le_tsum (trunc n) fun _ _=>sq_nonneg _).trans_eq
      (slot_sum u).tsum_eq
  apply p.hasSum_iff.mpr
  exact tendsto_nhds_unique (p.hasSum.comp trunc_limit)
    (((slot_sum u).comp trunc_limit).congr fun n=>(rotate_cost K (panels n) u h).symm)

def turnInputs (h:∀ k,‖K k‖=1):Input→ₗᵢ[ℝ] Input where
  toFun u:=slots (rotate_bound K u h).summable
  map_add' u v:=by
    ext i
    exact congrFun (rotate_add K u v) i
  map_smul' r u:=by
    ext i
    exact congrFun (rotate_smul K u r) i
  norm_map' u:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (slot_sum (slots (rotate_bound K u h).summable)).unique (rotate_bound K u h)

end Space
end UV.PhotonLimit

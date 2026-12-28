import UV.OpticalEndpointCirclePrefixes

/-! Simultaneous small-time control of all spatial modes along the coupled decreasing prefix family. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

variable (l : ℤ) (q : M.History)

def loadAt (n : ℕ) (k : Site) := Flow.area (M.driveAt l k q) (M.shorter n).T

theorem load_nn (n : ℕ) (k : Site) : 0≤M.loadAt l q n k :=
  Flow.area_nn _ (M.shorter n).ht.le

theorem load_le (n : ℕ) (k : Site) : M.loadAt l q n k ≤ M.loadAt l q 0 k :=
  Flow.area_mono (M.driveAt_c l k q) (M.shorter_le n)

theorem load_sum (hq : M.inside q.1) (n : ℕ) : Summable (M.loadAt l q n) := by
  obtain ⟨C,_,b⟩:=M.finite_cost
  apply summable_of_sum_le (c:=C*M.B q.1) (fun k=>M.load_nn l q n k)
  intro s
  exact (Finset.sum_le_sum (s:=s) (fun k _=>M.load_le l q n k)).trans
    (b q.1 hq _ (M.shift_c l q) (M.shift_unit l q) s)

theorem load_vanish (hq : M.inside q.1) :
    Tendsto (fun n=>∑' k,M.loadAt l q n k) atTop (𝓝 0) := by
  have lim : ∀ k, Tendsto (fun n=>M.loadAt l q n k) atTop (𝓝 0) := by
    intro k
    have h := (Flow.area_d (M.driveAt_c l k q) 0).continuousAt.tendsto.comp M.to_origin
    simpa only [Function.comp_def,loadAt,Flow.area,intervalIntegral.integral_same] using h
  have b : ∀ᶠ n in atTop, ∀ k,‖M.loadAt l q n k‖≤M.loadAt l q 0 k := by
    refine Eventually.of_forall fun n k=>?_
    rw [Real.norm_of_nonneg (M.load_nn l q n k)]
    exact M.load_le l q n k
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f:=M.loadAt l q) (g:=fun _=>0) (M.load_sum l q hq 0) lim b

theorem kept_small (n : ℕ) (k : Site) :
    ‖(M.shorter n).kept l k (M.prefixAt q n)‖≤exp (M.loadAt l q n k) ∧
    ‖(M.shorter n).kept l k (M.prefixAt q n)-1‖≤exp (M.loadAt l q n k)*M.loadAt l q n k := by
  rw [M.prefix_slot]
  exact ⟨(Flow.vacuum_band M.hm (M.driveAt_c l k q) (M.shorter n).ht.le).2,
    Flow.defect M.hm (M.driveAt_c l k q) (M.shorter n).ht.le⟩

end Model

end UV.OpticalMoment

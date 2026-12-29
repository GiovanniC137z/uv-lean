import UV.RelativisticFlightSeaChord

/-! Independent chord fractions translate every charged symbol by the same increment. The bound is uniform in that translation and in the external starting momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
namespace HeatHop
variable {M} (A:M.HeatHop n) (u:M.Trial n) (h:M.ready u)

variable {t:ℝ} (a:t∈Icc 0 M.T) (y:S) (s:Finset Site)
include h a
theorem slide_raw (v:A.Fractions):
    ∑ k∈s,‖A.raw u.1 u.2.2 t (M.momentum k+y) v‖^2≤
      M.tollOf A.squareFee u h^2*M.demand u.1.1 t:=by
  obtain ⟨l,b⟩:=M.squared_envelope.choose_spec.2 _ (M.inside_point h.1 a) (y+A.delta u.2.2 v)
  refine le_trans ?_ (le_of_eq (show M.tollOf A.localFee u h^2*(M.squareConstant*M.demand u.1.1 t)
      =M.tollOf A.squareFee u h^2*M.demand u.1.1 t by
    rw [tollOf,tollOf,squareFee,M.amount_join,M.amount_fixed,mul_pow,
      sq_sqrt M.squareConstant_nn,mul_assoc]))
  apply le_trans _ (mul_le_mul_of_nonneg_left ((l.sum_le_tsum s
    (fun _ _=>sq_nonneg _)).trans b) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [←mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [tollOf,localFee,M.amount_join,M.amount_fixed,←add_assoc,mul_right_comm]
  exact A.raw_bound _ _ h.1 h.2 a _ _

theorem slide:
    ∑ k∈s,‖A.avg u t (M.momentum k+y)‖^2≤M.tollOf A.squareFee u h^2*M.demand u.1.1 t:=by
  apply (Finset.sum_le_sum (fun k (_:k∈s)=>A.avg_sq u h a (M.momentum k+y))).trans
  rw [←integral_finset_sum _ (fun k _=>A.raw_int u h a _ 2)]
  apply (integral_mono (integrable_finset_sum _ (fun k _=>A.raw_int u h a _ 2))
    (integrable_const _) (A.slide_raw u h a y s)).trans
  simp [integral_const]
end HeatHop

end Model

end UV.OpticalMoment

import UV.RelativisticFlightTowerOperator

/-! The two squared estimates are uniform over external times. The counting bound precedes integration over either internal level. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
variable (D:Hop)

namespace Ribbon
variable {M} (A:Ribbon M n)
variable (u:Modes Photon n)

variable (M)
def sample:=capacity M*(law M D).real univ
def whole:=sample M D*(law M D).real univ

theorem sample_nn:0≤sample M D:=mul_nonneg (capacity_nn M) measureReal_nonneg
theorem whole_nn:0≤whole M D:=mul_nonneg (sample_nn ..) measureReal_nonneg

variable {M}
def rowFee:=(A.fee D).join (Fee.scalar (√(sample M D)) (Real.sqrt_nonneg _))
def totalFee:=(A.fee D).join (Fee.scalar (√(whole M D)) (Real.sqrt_nonneg _))

theorem section_int (k:Site) (x:Point):
    Integrable (fun y=>‖(A.kernel D (u,k)).val x y‖^2) (law M D):=by
  let K:=A.kernel D (u,k)
  have a:Measurable (K.val x):=K.measurable.comp (f:=fun y:Point=>(x,y)) (measurable_const.prodMk measurable_id)
  exact Integrable.of_bound (a.norm.pow_const 2).aestronglyMeasurable (K.bound^2)
    (.of_forall fun y=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.bounded x y) _)

variable {a:ℝ} (h:0<a) (w:a≤(A.fee D).gain)
include h w
theorem finite_sum (x y:Point) (s:Finset Site):
    ∑ k∈s,‖(A.kernel D (u,k)).val x y‖^2≤(A.fee D).due M a u^2*capacity M:=by
  have t:=A.hop.tails_paid u (A.y u)
  refine le_trans (b:=∑ k∈s,(A.fee D).due M a u^2*A.hop.tails u (A.y u) k)
    (Finset.sum_le_sum fun k _=>?_) ?_
  · refine (pow_le_pow_left₀ (norm_nonneg _) (A.bound D (u,k) x y h w) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq];exact mul_le_of_le_one_right (A.hop.tails_nn ..) (A.hop.tails_le ..)) (sq_nonneg _)
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((t.1.sum_le_tsum s (fun _ _=>A.hop.tails_nn ..)).trans t.2) (sq_nonneg _)

theorem row_bound (x:Point) (s:Finset Site):
    ∑ k∈s,‖A.out D (u,k) x‖^2≤(A.fee D).due M a u^2*sample M D:=by
  simp_rw [out,row_mass]
  rw [←integral_finset_sum _ (fun k _=>A.section_int D u k x)]
  refine (integral_mono (integrable_finset_sum _ fun k _=>A.section_int D u k x)
    (integrable_const _) (fun y=>A.finite_sum D u h w x y s)).trans_eq ?_
  rw [integral_const,smul_eq_mul,sample]
  ring

def squares (z:Shot n):=squareCost (law M D) (A.kernel D z)
theorem total_bound (s:Finset Site):
    ∑ k∈s,A.squares D (u,k)≤(A.fee D).due M a u^2*whole M D:=by
  let μ:=law M D
  have i (k:Site):=Magnetic.square_int μ (A.kernel D (u,k))
  have e (k:Site):A.squares D (u,k)=∫ x,∫ y,‖(A.kernel D (u,k)).val x y‖^2 ∂μ ∂μ:=
    integral_prod _ (i k)
  simp_rw [e]
  rw [←integral_finset_sum _ (fun k _=>(i k).integral_prod_left)]
  refine (integral_mono (integrable_finset_sum _ fun k _=>(i k).integral_prod_left)
    (integrable_const ((A.fee D).due M a u^2*sample M D)) ?_).trans_eq ?_
  · intro x
    have a:=A.row_bound D u h w x s
    simp_rw [out,row_mass] at a
    exact a
  rw [integral_const,smul_eq_mul,whole]
  unfold μ;ring

end Ribbon

end Visits
end Tower
end Model
end UV.OpticalMoment

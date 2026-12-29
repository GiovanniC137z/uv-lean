import UV.RelativisticFlightSeaBound

/-! The vacuum is relative to the empty diagonal transfer. Absolute convergence of the Schur products follows from summability of the squared hopping bills. The defect tends to zero with the length of the slab. -/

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
variable (D:PairSpecies d)

variable (q:M.History) (h:M.inside q.1)
def chargedProduct (s:Finset Site):=∏ k∈s,M.bandDet D q k
def seaVac:=∏' k,M.bandDet D q k
theorem band_defect (k:Site):
    ‖M.bandDet D q k-1‖≤exp (M.T*M.bandCost D q k)-1:=
  (M.particle k).off_defect _ _ _
theorem band_cap (k:Site):‖M.bandDet D q k‖≤exp (M.T*M.bandCost D q k):=by
  apply ((M.particle k).off_det (M.pairEntry D q k) (spinCount d) (M.filmBasis d)).trans
  rw [(M.particle k).slab_volume];exact le_rfl

theorem band_defect' (k:Site):
    ‖M.bandDet D q k-1‖≤exp (M.T*M.bandCost D q k)*(M.T*M.bandCost D q k):=by
  refine (M.band_defect D q k).trans ?_
  let x:=M.T*M.bandCost D q k
  have e:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (exp_nonneg x)
  rw [←Real.exp_add,add_neg_cancel,exp_zero] at e
  change exp x-1≤exp x*x
  linarith
include h
theorem sea_product:
    Summable (fun k=>‖M.bandDet D q k-1‖) ∧
    Tendsto (M.chargedProduct D q) atTop (𝓝 (M.seaVac D q)):=by
  have a:Summable (M.bandCost D q):=summable_of_sum_le (M.band_nn D q) (M.finite_bill D q h)
  have b:Summable (fun k=>‖M.bandDet D q k-1‖):=by
    apply ((a.mul_left M.T).mul_left (exp (M.T*(M.seaRate D*M.B q.1)))).of_nonneg_of_le
      (fun _=>norm_nonneg _)
    intro k
    exact (M.band_defect' D q k).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (M.band_le D q h k) M.ht.le))
      (mul_nonneg M.ht.le (M.band_nn D q k)))
  have e:=multipliable_one_add_of_summable (f:=fun k=>M.bandDet D q k-1) b
  simp only [show ∀ z:ℂ,1+(z-1)=z by intro z;ring] at e
  exact ⟨b,e.hasProd⟩

theorem product_cap (s:Finset Site):
    ‖M.chargedProduct D q s‖≤exp (M.T*(M.seaRate D*M.B q.1)):=by
  rw [chargedProduct,norm_prod]
  apply (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun k _=>M.band_cap D q k)).trans
  rw [←exp_sum,←Finset.mul_sum]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (M.finite_bill D q h s) M.ht.le)

theorem sea_bound:‖M.seaVac D q‖≤exp (M.T*(M.seaRate D*M.B q.1)):=
  le_of_tendsto' (M.sea_product D q h).2.norm (M.product_cap D q h)

end Model

end UV.OpticalMoment

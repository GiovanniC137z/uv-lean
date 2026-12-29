import UV.RelativisticFlightSeaProduct

/-! The determinant tends to one on short intervals. The bound uses one common exponential, independently of how many spin and lattice channels are retained. -/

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

theorem finite_defect (q:M.History) (s:Finset Site):
    ‖M.chargedProduct D q s-1‖≤exp (M.T*∑ k∈s,M.bandCost D q k)-1:=by
  unfold chargedProduct
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert k s a ih=>
    rw [Finset.prod_insert a,Finset.sum_insert a,mul_add,exp_add]
    rw [show ∀ x y:ℂ,x*y-1=x*(y-1)+(x-1) by intros;ring]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    apply (add_le_add (mul_le_mul (M.band_cap D q k) ih (norm_nonneg _) (exp_nonneg _))
      (M.band_defect D q k)).trans
    exact le_of_eq (by ring)
theorem sea_defect (q:M.History) (h:M.inside q.1):
    ‖M.seaVac D q-1‖≤exp (M.T*(M.seaRate D*M.B q.1))-1:=by
  refine le_of_tendsto' ((M.sea_product D q h).2.sub_const (1:ℂ)).norm fun s=>?_
  exact (M.finite_defect D q s).trans (sub_le_sub (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (M.finite_bill D q h s) M.ht.le)) le_rfl)

theorem product_m (s:Finset Site):Measurable (fun q=>M.chargedProduct D q s):=
  Finset.measurable_prod _ fun k _=>M.bandDet_m D k

theorem sea_meas:Measurable (M.seaVac D):=by
  apply measurable_of_tendsto_metrizable' atTop (M.product_m D)
  apply tendsto_pi_nhds.mpr
  intro q
  by_cases h:M.inside q.1
  · exact (M.sea_product D q h).2
  have a (k:Site):M.bandDet D q k=1:=by
    have e:=M.band_defect D q k
    simpa [bandCost,chargeCost,blockBill,squareCost,Entry.atTime,pairEntry,spinAmplitude,h,
      sub_eq_zero] using e
  simp [chargedProduct,seaVac,a]

end Model

end UV.OpticalMoment

import UV.OpticalEndpointArbitraryLink
import UV.OpticalEndpointArbitrarySpinMode
import UV.OpticalEndpointArbitraryConnect

/-! Common determinant, independent sections, positive real-charge average, all finite-order dressed graph and normalization conclusions on the finite slab. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



open AllStrength SlabKernel UV.SlabPhoton Hopping
open UV.FixedShell.Coeff
variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)

def arbitraryClaims {cal:Bool} (M:Model cal) {I:Type} [DecidableEq I] [Countable I]
    (b:M.CarrierBasis I) (R:M.SlabState) : Prop :=
  (∀ (J:Type) [Countable J] (d:HilbertBasis J ℝ NoiseSpace) (e:ℝ),
    let Z:=fun x:M.Path × (J→ℝ)=>M.movingDet b x.1 (M.gauge d x) e
    Integrable Z (R.ρ.prod (white J)) ∧ 0<∫ x,Z x ∂R.ρ.prod (white J)) ∧
  (∀ (J:Type) [Countable J] (d:HilbertBasis J ℝ NoiseSpace),
    (∫ x:M.Path × (J→ℝ),(M.movingDet b x.1 (M.gauge d x) 0:ℂ) ∂R.ρ.prod (white J))=
      (M.fullVacuum b R).value) ∧
  (∀ (p:M.Path) (A:Flux) (e:ℝ),
    let K:=M.movingBackground p A e
    let D:=M.slabTerms K M.meshLaw b
    D.live ∧ D.det=(M.movingDet b p A e:ℂ) ∧ 0<M.movingDet b p A e ∧
    (∀ (J:Type) [DecidableEq J] (d:M.CarrierBasis J),
      let U:=M.fullOp K.toEntry M.meshLaw false
      let V:=M.fullOp K.toEntry M.meshLaw true
      Tendsto (fun s:Finset I × Finset J=>
        (Matrix.fromBlocks 1 (schurBetween d b s.2 s.1 U) (schurBetween b d s.1 s.2 V) 1).det)
        atTop (𝓝 D.det))) ∧
  (∀ q:M.Unscaled,(M.dressedTerm b R q).good) ∧
  ∀ (vac tested:M.MovingOrders) (n:ℕ),
    let D:=M.coupledVac b R vac
    let A:=M.coupledActs b R tested
    let Q:=quotient (sum (D 0)) A D
    0<(sum (D 0)).re ∧ (sum (D 0)).im=0 ∧ Good (D n) ∧ Good (A n) ∧
    Good (Q n) ∧ Good (logarithm D n) ∧
    sum (D 0)*sum (Q n)+(∑ i:Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
    ∀ F, Polynomial Q F→Good F ∧ ‖sum F‖≤UV.FixedShell.Coeff.weight F

theorem arbitrary_complete {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a) :
    M.arbitraryClaims b (M.groundSlab f) := by
  refine ⟨fun _ _ d e=>M.full_maxwell b f d e,
    fun J _ d=>M.zero_charge_average b _ (white J) (M.gauge d),?_,
    M.dressed_absolute b _,M.dressed_connected b _⟩
  intro p A e K D
  have eq:D.det=(M.movingDet b p A e:ℂ):=M.slab_real K _ b
  refine ⟨M.slab_live K _ b,eq,M.movingDet_pos b p A e,?_⟩
  intro J _ d U V
  rw [eq]
  exact M.slab_sections K _ b d

theorem physical_moving_allg (j:Gap.Sector) :
    let a:=Hopping.free j
    let f:=freeProfile a
    let U:=M.unscaled
    let R:=U.groundSlab f
    (∃ J:Type,Countable J ∧ Nonempty (HilbertBasis J ℝ NoiseSpace)) ∧
    (∃ L:Type,Countable L ∧ Nonempty (U.CarrierBasis L)) ∧
    (∀ t∈Icc (0:ℝ) M.T,R.ρ.map (fun p=>p.val t)=
      radialMeasure.withDensity (fun r=>ENNReal.ofReal (a.u r^2))) ∧
    (∀ p:U.Path,∀ t∈Icc (0:ℝ) M.T,U.lapseAt p t^2=M.κ*p.val t ∧
      U.aperture p t=p.val t) ∧
    (∀ (L:Type) [DecidableEq L] [Countable L] (c:U.CarrierBasis L),U.arbitraryClaims c R) := by
  intro a f U R
  refine ⟨SlabOrder.has_noise_basis,U.has_carrier_basis,fun t h=>(U.stationary_marginal f h).trans
    f.marginal_eq,?_,fun _ _ _ c=>U.arbitrary_complete c f⟩
  intro p t h
  have d:=M.unscaled_data p h 0
  refine ⟨?_,d.2.1⟩
  rw [lapseAt,U.clip_self h,U.spread_sq]
  exact d.1

end Model

end UV.OpticalMoment

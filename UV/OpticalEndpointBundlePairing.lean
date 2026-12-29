import UV.OpticalEndpointBundleGroup
import UV.OpticalEndpointFubini

/-! A photon mode appears once on each incidence list. This converts the two endpoint products exactly to one integrable square per momentum, before the geometric average. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical
variable {n:ℕ}

variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {V:ℝ} {P Q:M.Ticket n} {F:M.Trial n→X→ℂ} {G:M.Trial n→Y→ℂ}

def paidPrice (V:ℝ) (P:M.Ticket n) (p:M.Path):=P.rate p*M.rayBill V p^n
theorem paid_price (v:0<V) (P:M.Ticket n) : M.Affordable (M.paidPrice V P) :=
  P.paid.mul ((M.ray_afford V v).pow n)

theorem debit_product (a:P.settled) (u:M.Trial n) (h:M.ready u) :
    M.debit V P u h=ENNReal.ofReal (P.rate u.1.1)*
      ∏ i,ENNReal.ofReal (M.ray V u.1.1 h.1 h.2 (u.2.2 i)^2) := by
  rw [debit,chargeBill,M.subtotal_full a.1,M.subtotal_full a.2,mul_assoc,
    ←sq,←Finset.prod_pow,ENNReal.ofReal_mul (P.paid.2.1 _),ENNReal.ofReal_prod_of_nonneg
      (fun i _=>sq_nonneg _)]

omit [SFinite μ] in
theorem pair_all (v:0<V) (e:M.Piece V P μ F) (a:P.settled) (q:M.History)
    (x:Rotor.Cell) (hp:M.inside q.1) (h:Gap.envelope q.1≠⊤) :
    (∫⁻ z,∫⁻ y,‖F (q,x,z) y‖ₑ ∂μ ∂tuples photonLaw n)≤
      ENNReal.ofReal (M.paidPrice V P q.1) := by
  let f:=fun _i:Fin n=>fun z:Photon=>ENNReal.ofReal (M.ray V q.1 hp h z^2)
  have m (i:Fin n):Measurable (f i):=((M.ray_m V q.1 hp h).pow_const (2:ℕ)).ennreal_ofReal
  refine le_trans (b:=∫⁻ z,ENNReal.ofReal (P.rate q.1)*(∏ i,f i (z i)) ∂tuples photonLaw n)
    (lintegral_mono (fun z=>(e.abs (q,x,z) ⟨hp,h⟩).trans_eq (M.debit_product a _ _))) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,independent photonLaw f m,paidPrice,
    ENNReal.ofReal_mul (P.paid.2.1 _),ENNReal.ofReal_pow ((M.ray_afford V v).2.1 _)]
  apply mul_le_mul' le_rfl
  simpa using Finset.prod_le_prod' (s:=Finset.univ)
    (f:=fun i:Fin n=>∫⁻ z,f i z ∂photonLaw)
    (g:=fun _=>ENNReal.ofReal (M.rayBill V q.1)) (fun _ _=>M.ray_cost V q.1 hp h v)

end Model

end UV.OpticalMoment

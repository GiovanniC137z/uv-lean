import UV.OpticalEndpointBundlePeriod

/-! Any differentiated upper hop, with independent signed lists on the same lift. The reversed lower entry is treated by the same adjoint estimate, including exchanged incidence lists. -/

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
variable (B:M.LiftData n) (V:ℝ) (σ:Fin n→Polarization) (l r:List (Fin n))

def contactAmount := B.C*gain (l.length+r.length)*M.electricC^(l.length+r.length)

def contactTicket : M.Ticket n := ⟨l,r,fun _=>M.contactAmount B l r,
  M.fixed_afford (mul_nonneg (mul_nonneg B.nn (gain_nn _)) (pow_nonneg M.electric_nonneg _))⟩

def contactSeries (v:0<V) : M.LiftSeries n where
  F u:=multiplyLift (B.F u) (multiplyLift (M.string V u.1.1 σ u.2.2 false l)
      (M.string V u.1.1 σ u.2.2 true r))
  m:=B.m.mul ((M.string_meas V σ false l).mul (M.string_meas V σ true r))
  amount u h:=M.chargeBill V (M.contactTicket B l r) u h
  valid u h:=by
    have x:=M.string_insert V u.1.1 h.1 h.2 σ u.2.2 v
    convert (B.base u).insert ((x false l).combine (x true r)) using 1
    simp only [chargeBill,contactTicket,contactAmount,pow_add]
    ring

structure Priced (V:ℝ) (P:M.Ticket n) (K:M.Trial n→Entry Mesh) : Prop where
  m:Family K
  square:∀ u h,M.chargeCost (K u) M.meshLaw ≤
    M.chargeBill V P u h ^2*M.spatialConstant*M.B u.1.1

theorem priced_contact (v:0<V) :
    M.Priced V (M.contactTicket B l r) (M.contactSeries B V σ l r v).entry :=
  ⟨(M.contactSeries B V σ l r v).meas,(M.contactSeries B V σ l r v).cost⟩

def bareTicket : M.Ticket n := .fixed (B.C*gain 0) (mul_nonneg B.nn (gain_nn _))

theorem priced_bare : M.Priced V (M.bareTicket B) B.bare.entry := by
  refine ⟨B.bare.meas,fun u h=>?_⟩
  rw [bareTicket,bill_fixed]
  exact B.bare.cost u h

variable {M} {P:M.Ticket n} {K:M.Trial n→Entry Mesh} {V:ℝ}

theorem Priced.dagger (f:M.Priced V P K) : M.Priced V P (fun u=>(K u).dagger) :=
  ⟨f.m.dagger,fun u h=>by rw [cost_flip];exact f.square u h⟩

theorem Priced.select (f:M.Priced V P K) (i:Bool) :
    M.Priced V P (fun u=>which (K u) i) := by
  cases i
  · exact f
  · exact f.dagger

end Model

end UV.OpticalMoment

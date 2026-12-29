import UV.OpticalEndpointBundleContact

/-! The undifferentiated interaction costs one real exponential in the original optical integral. The resolvent and all open-line factors need only products of square roots and finite powers. -/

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
variable (B:M.LiftData n)

theorem Affordable.root {M:Model} {A:M.Path→ℝ} (q:M.Affordable A) :
    M.Affordable (fun p=>sqrt (A p)) := by
  apply ((M.fixed_afford zero_le_one).add q).below q.1.sqrt
  intro p
  have a:=q.2.1 p
  exact ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩⟩

def factorCost (p:M.Path) := √(M.spatialConstant*M.B p)
def massRate (p:M.Path):=(B.C*gain 0)^2*M.spatialConstant*M.B p
def capTotal (p:M.Path) := 1+sqrt (M.slab.real univ*M.massRate B p)
def inverseTotal (p:M.Path) := 1+M.capTotal B p*(1+M.massRate B p*M.m⁻¹)*M.capTotal B p
def incomingRate (p:M.Path) := M.inverseTotal B p*sqrt (M.slab.real univ)
def terminalRate (p:M.Path) := M.factorCost p+sqrt (M.massRate B p)*
  (M.incomingRate B p*M.factorCost p)
def pairRate (p:M.Path) := 1+sqrt (M.massRate B p)*M.incomingRate B p

theorem factor_paid : M.Affordable M.factorCost :=
  ((M.fixed_afford M.spatialConstant_nn).mul M.B_afford).root

theorem mass_paid : M.Affordable (M.massRate B) :=
  (M.fixed_afford (mul_nonneg (sq_nonneg _) M.spatialConstant_nn)).mul M.B_afford

theorem cap_paid : M.Affordable (M.capTotal B) :=
  (M.fixed_afford zero_le_one).add
    (((M.fixed_afford measureReal_nonneg).mul (M.mass_paid B)).root)

theorem inverse_paid : M.Affordable (M.inverseTotal B) := by
  have m:=(M.mass_paid B).mul (M.fixed_afford (inv_nonneg.mpr M.hm.le))
  have c:=M.cap_paid B
  have o:=M.fixed_afford zero_le_one
  exact o.add ((c.mul (o.add m)).mul c)

theorem incoming_paid : M.Affordable (M.incomingRate B) :=
  (M.inverse_paid B).mul (M.fixed_afford (sqrt_nonneg _))

theorem terminal_paid : M.Affordable (M.terminalRate B) :=
  M.factor_paid.add ((M.mass_paid B).root.mul ((M.incoming_paid B).mul M.factor_paid))

theorem pair_paid : M.Affordable (M.pairRate B) :=
  (M.fixed_afford zero_le_one).add ((M.mass_paid B).root.mul (M.incoming_paid B))

def determinantRate:=M.slab.real univ*((B.C*gain 0)^2*M.spatialConstant)
theorem base_cost (u:M.Trial n) (h:M.ready u) :
    M.chargeCost (B.bare.entry u) M.meshLaw ≤ M.massRate B u.1.1 :=
  B.bare.cost u h

theorem bare_inverse (u:M.Trial n) (h:M.ready u) :
    M.blockRate (B.bare.entry u) M.meshLaw ≤ M.inverseTotal B u.1.1 := by
  have c:=M.base_cost B u h
  have d:=M.chargeCost_nn (B.bare.entry u) M.meshLaw
  have e:=d.trans c
  have w:=M.hm
  unfold blockRate capRate costRate inverseTotal capTotal
  rw [div_eq_mul_inv]
  gcongr

end Model

end UV.OpticalMoment

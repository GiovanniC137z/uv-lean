import UV.OpticalEndpointBundleResponse

/-! Complete the two lists of physical incidences with the test insertions. No spatial delta or zero harmonic is substituted for a photon mode. -/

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

variable {I:Type} [Countable I] [DecidableEq I] (b:M.CarrierBasis I) (B:M.LiftData n)


variable (a c:Fin n→Packet) (l r:List (Fin n))
theorem tested_side (s:List (Fin n)) (e:exactList (s++l)) (p:M.Path)
    (hp:M.inside p) (h:Gap.envelope p≠⊤) (z:Modes Photon n) :
    ENNReal.ofReal (M.subtotal V p hp h z s) * ‖packetRow a l z‖ₑ≤
      ∏ i,M.testedRay V p hp h (a i) (z i) := by
  let G (i:Fin n):=M.testedRay V p hp h (a i) (z i)
  have b:ENNReal.ofReal (M.subtotal V p hp h z s)≤(s.map G).prod:=by
    clear e
    induction s with
    | nil=>simp [subtotal]
    | cons i s ih=>
      rw [show M.subtotal V p hp h z (i::s)=M.ray V p hp h (z i)*M.subtotal V p hp h z s by
        simp [subtotal],ENNReal.ofReal_mul (M.ray_nn ..),List.map_cons,List.prod_cons]
      exact mul_le_mul' (le_max_left _ _) ih
  have d:‖packetRow a l z‖ₑ≤(l.map G).prod:=by
    clear e
    induction l with
    | nil=>simp [packetRow]
    | cons i l ih=>
      rw [show packetRow a (i::l) z=(a i).f (z i)*packetRow a l z by simp [packetRow],
        enorm_mul,List.map_cons,List.prod_cons]
      exact mul_le_mul' (le_max_right _ _) ih
  refine (mul_le_mul' b d).trans_eq ?_
  rw [←List.prod_append,←List.map_append,(List.Perm.map _ e).prod_eq,List.map_ofFn,List.prod_ofFn]
  rfl

def testedValue (F:M.Trial n→X→ℂ) (u:M.Trial n) (x:X) :=
  packetRow a l u.2.2*packetRow c r u.2.2*F u x

omit [SFinite μ] in
theorem tested_value_m (e:M.Piece V P μ F) :
    Measurable (Function.uncurry (M.testedValue a c l r F)) :=
  (((packetRow_m a l).comp measurable_fst.snd.snd).mul
    ((packetRow_m c r).comp measurable_fst.snd.snd)).mul e.m

def packetPrice (V:ℝ) (P:M.Ticket n) (p:M.Path) := P.rate p*(M.rayBill V p+1)^n
theorem packet_paid (v:0<V) (P:M.Ticket n) : M.Affordable (M.packetPrice V P) :=
  P.paid.mul (((M.ray_afford V v).add (M.fixed_afford zero_le_one)).pow n)

end Model

end UV.OpticalMoment

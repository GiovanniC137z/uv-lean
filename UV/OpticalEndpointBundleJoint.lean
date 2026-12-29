import UV.OpticalEndpointBundleProbeRow

/-! Absolute joint integration of carrier kernels, contacts and arbitrary photon test packets. Each photon has its own two incidences and uses the full frequency line. -/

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


structure JointPiece (A:M.Path→ℝ) (μ:Measure X) (F:M.Trial n→X→ℂ) : Prop where
  m:Measurable (Function.uncurry F)
  bd:∀ q:M.History,∀ w:Rotor.Cell,M.inside q.1→Gap.envelope q.1≠⊤→
    (∫⁻ z,∫⁻ y,‖F (q,w,z) y‖ₑ ∂μ ∂tuples photonLaw n)≤ENNReal.ofReal (A q.1)

omit [SFinite μ] in
theorem joint_piece (v:0<V) (e:M.Piece V P μ F) (a:P.settled) :
    M.JointPiece (M.paidPrice V P) μ F :=
  ⟨e.m,M.pair_all v e a⟩

variable (a c:Fin n→Packet) (l r:List (Fin n)) (v:0<V)
    (e:M.Piece V P μ F) (d:exactList (P.left++l)) (g:exactList (P.right++r))

include v e d g in
omit [SFinite μ] in
theorem tested_joint :
    M.JointPiece (M.packetPrice V P) μ (M.testedValue a c l r F) := by
  refine ⟨M.tested_value_m a c l r e,?_⟩
  intro q w hp h
  let L:=M.testedRay V q.1 hp h
  let f (i:Fin n) (x:Photon):=L (a i) x*L (c i) x
  have m (i:Fin n):Measurable (f i):=(M.tested_mono V q.1 hp h _).mul (M.tested_mono V q.1 hp h _)
  refine le_trans (b:=∫⁻ z,ENNReal.ofReal (P.rate q.1)*(∏ i,f i (z i)) ∂tuples photonLaw n) ?_ ?_
  · apply lintegral_mono
    intro z
    simp only [testedValue,enorm_mul]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
    refine (mul_le_mul' le_rfl (e.abs (q,w,z) ⟨hp,h⟩)).trans ?_
    rw [debit,chargeBill,ENNReal.ofReal_mul (mul_nonneg (P.paid.2.1 _) (M.subtotal_nn ..)),
      ENNReal.ofReal_mul (P.paid.2.1 _)]
    simp only [f,Finset.prod_mul_distrib]
    refine le_trans ?_ (mul_le_mul' le_rfl (mul_le_mul'
      (M.tested_side (V:=V) a l P.left d _ hp h z) (M.tested_side (V:=V) c r P.right g _ hp h z)))
    dsimp only
    exact le_of_eq (by ac_rfl)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,independent photonLaw f m,packetPrice,
    ENNReal.ofReal_mul (P.paid.2.1 _),
    ENNReal.ofReal_pow (add_nonneg ((M.ray_afford V v).2.1 _) zero_le_one)]
  apply mul_le_mul' le_rfl
  simpa using Finset.prod_le_prod' (s:=Finset.univ)
    (f:=fun i:Fin n=>∫⁻ z,f i z ∂photonLaw)
    (g:=fun _=>ENNReal.ofReal (M.rayBill V q.1+1))
    (fun i _=>M.tested_pair V q.1 hp h v (a i) (c i))

end Model

end UV.OpticalMoment

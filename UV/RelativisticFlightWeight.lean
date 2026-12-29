import UV.RelativisticFlightJoint
import UV.OpticalEndpointBundleNumerator

/-! The onsite diagonal reference has unit vacuum. A dressed Fredholm factor may be included once with its actual radial exponential cost. -/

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
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q:M.Ticket n} {F:M.Trial n→X→ℂ} {G:M.Trial n→Y→ℂ}

open UV.FixedShell

structure FlightWeight (n:ℕ) where
  pref:M.Trial n→ℂ
  meas:Measurable pref
  rate:ℝ
  ceiling:∀ u,M.ready u→‖pref u‖≤exp (rate*M.B u.1.1)

def emptyWeight (n:ℕ):M.FlightWeight n where
  pref:=fun _=>1
  meas:=measurable_const
  rate:=0
  ceiling _ _:=by simp

variable (B:M.FlightWeight n)
def flightInsertion (F:M.Trial n→X→ℂ) (x y:State) (s:M.Trial n × X) :=
  M.diagonalWeight x y s.1 * B.pref s.1 * F s.1 s.2

omit [SFinite μ] in
theorem flightInsertion_m {R₀:M.Path→ℝ} (e:M.JointPiece R₀ μ F) (x y:State) :
    Measurable (M.flightInsertion B F x y) :=
  (((M.diagonal_meas x y).mul B.meas).comp measurable_fst).mul e.m

variable {R₀:M.Path→ℝ}

omit [SFinite μ] in
theorem flight_conditioned (e:M.JointPiece R₀ μ F) (x y:State) (q:M.History)
    (z:Rotor.Cell) (h:M.inside q.1 ∧ Gap.envelope q.1≠⊤) :
    (∫⁻ m,∫⁻ s,‖M.flightInsertion B F x y ((q,z,m),s)‖ₑ ∂μ ∂tuples photonLaw n)≤
      M.mass x y q*ENNReal.ofReal (M.tilted (B.rate) R₀ q.1) := by
  let E:=exp (B.rate*M.B q.1)
  have d:=exp_pos (B.rate*M.B q.1)
  calc
    _≤∫⁻ m,(M.mass x y q*ENNReal.ofReal E)*(∫⁻ s,‖F (q,z,m) s‖ₑ ∂μ) ∂tuples photonLaw n := by
      apply lintegral_mono
      intro m
      simp only [flightInsertion,enorm_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      apply mul_le_mul' _ le_rfl
      apply mul_le_mul' (M.diagonal_cap x y (q,z,m))
      rw [←ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (B.ceiling (q,z,m) h)
    _≤_:= by
      have w:M.mass x y q≠⊤:=ENNReal.mul_ne_top enorm_ne_top enorm_ne_top
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top w ENNReal.ofReal_ne_top)]
      refine (mul_le_mul' le_rfl (e.bd q z h.1 h.2)).trans_eq ?_
      rw [mul_assoc,tilted,mul_comm (R₀ _),ENNReal.ofReal_mul d.le]

theorem flight_uniform (a:M.Affordable R₀) (C:ℝ) :
    ∃ D:ℝ,0≤D ∧ ∀ (B:M.FlightWeight n),B.rate=C→
      ∀ {Y:Type} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν] {G:M.Trial n→Y→ℂ},
        M.JointPiece R₀ ν G→∀ x y:State,Integrable (M.flightInsertion B G x y)
          ((M.trialLaw n).prod ν) ∧
        (∫ s,‖M.flightInsertion B G x y s‖ ∂(M.trialLaw n).prod ν)≤‖x‖*(D*‖y‖) := by
  obtain ⟨D,d,m⟩:=M.polar_bound a C
  refine ⟨D,d,?_⟩
  intro H h Z _ ρ _ A e x y
  have g:(∫⁻ s,‖M.flightInsertion H A x y s‖ₑ ∂(M.trialLaw n).prod ρ)≤
      ENNReal.ofReal (‖x‖*(D*‖y‖)) := by
    refine (lintegral_prod_le _).trans ((lintegral_prod_le _).trans ?_)
    apply le_trans _ (m x y)
    apply lintegral_mono_ae
    filter_upwards [M.ready_geo] with q w
    refine (lintegral_prod_le _).trans ?_
    refine le_trans ?_ ((lintegral_const (μ:=Rotor.cube) _).trans (by rw [measure_univ,mul_one])).le
    apply lintegral_mono
    intro z
    rw [←h]
    exact M.flight_conditioned H e x y q z w
  have i:Integrable (M.flightInsertion H A x y) ((M.trialLaw n).prod ρ):=
    ⟨(M.flightInsertion_m H e x y).aestronglyMeasurable,g.trans_lt ENNReal.ofReal_lt_top⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at g
  exact ⟨i,g⟩

end Model

end UV.OpticalMoment

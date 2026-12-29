import UV.OpticalEndpointBundleObservable

/-! One bound works simultaneously for every flux and every frame. All spatial and temporal carrier variables are still inside the absolute integral, together with the joint photon law. -/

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

variable {R₀:M.Path→ℝ}

omit [SFinite μ] in
theorem conditioned_sum (e:M.JointPiece R₀ μ F) (x y:State) (q:M.History)
    (z:Rotor.Cell) (h:M.inside q.1 ∧ Gap.envelope q.1≠⊤) :
    (∫⁻ m,∫⁻ s,‖M.insertionValue b B F x y ((q,z,m),s)‖ₑ ∂μ ∂tuples photonLaw n)≤
      M.mass x y q*ENNReal.ofReal (M.tilted (M.determinantRate B) R₀ q.1) := by
  let E:=exp (M.determinantRate B*M.B q.1)
  have d:=exp_pos (M.determinantRate B*M.B q.1)
  calc
    _≤∫⁻ m,(M.mass x y q*ENNReal.ofReal E)*(∫⁻ s,‖F (q,z,m) s‖ₑ ∂μ) ∂tuples photonLaw n := by
      apply lintegral_mono
      intro m
      simp only [insertionValue,enorm_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      apply mul_le_mul' _ le_rfl
      apply mul_le_mul' (M.diagonal_cap x y (q,z,m))
      rw [←ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (M.off_exp b B (q,z,m) h)
    _≤_:= by
      have w:M.mass x y q≠⊤:=ENNReal.mul_ne_top enorm_ne_top enorm_ne_top
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top w ENNReal.ofReal_ne_top)]
      refine (mul_le_mul' le_rfl (e.bd q z h.1 h.2)).trans_eq ?_
      rw [mul_assoc,tilted,mul_comm (R₀ _),ENNReal.ofReal_mul d.le]

theorem magnetic_uniform (a:M.Affordable R₀) (C:ℝ) :
    ∃ D:ℝ,0≤D ∧ ∀ {I:Type} [Countable I] [DecidableEq I] (b:M.CarrierBasis I)
      (B:M.LiftData n),M.determinantRate B=C→
      ∀ {Y:Type} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν] {G:M.Trial n→Y→ℂ},
        M.JointPiece R₀ ν G→∀ x y:State,Integrable (M.insertionValue b B G x y)
          ((M.trialLaw n).prod ν) ∧
        (∫ s,‖M.insertionValue b B G x y s‖ ∂(M.trialLaw n).prod ν)≤‖x‖*(D*‖y‖) := by
  obtain ⟨D,d,m⟩:=M.polar_bound a C
  refine ⟨D,d,?_⟩
  intro J _ _ c H h Z _ ρ _ A e x y
  have g:(∫⁻ s,‖M.insertionValue c H A x y s‖ₑ ∂(M.trialLaw n).prod ρ)≤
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
    exact M.conditioned_sum c H e x y q z w
  have i:Integrable (M.insertionValue c H A x y) ((M.trialLaw n).prod ρ):=
    ⟨(M.insertion_meas c H e x y).aestronglyMeasurable,g.trans_lt ENNReal.ofReal_lt_top⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at g
  exact ⟨i,g⟩

end Model

end UV.OpticalMoment

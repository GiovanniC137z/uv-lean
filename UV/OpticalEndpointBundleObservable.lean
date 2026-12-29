import UV.OpticalEndpointBundleJoint
import UV.OpticalEndpointBundleWeight
import UV.OpticalEndpointCirclePreparation

/-! The unnormalized amplitude, with one onsite determinant, one full polar path, and one initial holonomy in the whole sector. The classical flux weight is kept separate. -/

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

abbrev trialLaw (n:ℕ) := M.geometry.prod (Rotor.cube.prod (tuples photonLaw n))

def diagonalWeight (x y:State) (u:M.Trial n) :=
  (M.decay:ℂ)*conj (x (M.endAt 0 u.1))*y (M.endAt M.T u.1)

def insertionValue (F:M.Trial n→X→ℂ) (x y:State) (s:M.Trial n × X) :=
  M.diagonalWeight x y s.1 * (M.offTerms (B.bare.entry s.1) M.meshLaw b).det * F s.1 s.2

theorem diagonal_meas (x y:State) : Measurable (M.diagonalWeight (n:=n) x y) :=
  (measurable_const.mul (Complex.continuous_conj.measurable.comp
    ((state_m x).comp ((M.end_m _).comp measurable_fst)))).mul
    ((state_m y).comp ((M.end_m _).comp measurable_fst))

theorem diagonal_cap (x y:State) (u:M.Trial n) :
    ‖M.diagonalWeight x y u‖ₑ≤M.mass x y u.1 := by
  have a : ‖(M.decay:ℂ)‖ₑ≤1 := by
    rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg M.decay_pos.le,ENNReal.ofReal_le_one]
    exact M.decay_le
  rw [diagonalWeight,enorm_mul,enorm_mul,←ofReal_norm_eq_enorm (conj _),Complex.norm_conj,
    ofReal_norm_eq_enorm]
  exact mul_le_mul' (mul_le_of_le_one_left' a) le_rfl

omit [SFinite μ] in
theorem insertion_meas {R₀:M.Path→ℝ} (e:M.JointPiece R₀ μ F) (x y:State) :
    Measurable (M.insertionValue b B F x y) :=
  (((M.diagonal_meas x y).mul (M.family_det M.meshLaw b B.bare.meas)).comp measurable_fst).mul e.m

theorem off_exp (u:M.Trial n) (h:M.ready u) :
    ‖(M.offTerms (B.bare.entry u) M.meshLaw b).det‖≤exp (M.determinantRate B*M.B u.1.1) := by
  refine (M.off_det _ _ b).trans (exp_le_exp.mpr ?_)
  rw [determinantRate,mul_assoc (M.slab.real univ)]
  exact mul_le_mul_of_nonneg_left (M.base_cost B u h) measureReal_nonneg

theorem ready_geo : ∀ᵐ q ∂M.geometry,M.inside q.1 ∧ Gap.envelope q.1≠⊤ := by
  have a:∀ᵐ p ∂M.geometry.map Prod.fst,Gap.envelope p≠⊤:= by
    rw [M.radial_marginal]
    exact Gap.finite_ae M.ht
  exact M.good_geo.and (ae_of_ae_map measurable_fst.aemeasurable a)

end Model

end UV.OpticalMoment

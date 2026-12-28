import UV.OpticalEndpointCircleSharedInverse

/-! Undo the ground energy shift for every matrix element, including the unmarked denominator. -/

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

def decay := exp (-(energy*M.T))
theorem decay_pos : 0<M.decay := exp_pos _
theorem decay_le : M.decay≤1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) M.ht.le))

variable (l : ℤ) (N : ℕ)

def kernelAt (v w : State) (q : M.History) := (M.decay:ℂ)*M.amplitude l N v w q
theorem kernelAt_m (v w : State) : Measurable (M.kernelAt l N v w) :=
  measurable_const.mul (M.amplitude_m l N v w)

theorem kernelAt_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ v w : State,∀ q : M.History,M.inside q.1→
      ‖M.kernelAt l N v w q‖ₑ≤M.mass v w q*ENNReal.ofReal (exp (C*M.B q.1)) := by
  obtain ⟨C,h,b⟩:=M.stock_bound l N
  refine ⟨C,h,fun v w q hq=>?_⟩
  rw [kernelAt,enorm_mul]
  have a : ‖(M.decay:ℂ)‖ₑ≤1 := by
    rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg M.decay_pos.le,ENNReal.ofReal_le_one]
    exact M.decay_le
  refine (mul_le_of_le_one_left' a).trans ?_
  rw [amplitude,halfAmp,entrance,if_pos rfl,enorm_mul,enorm_mul,←ofReal_norm (conj _),Complex.norm_conj,
    ofReal_norm,mass,mul_right_comm]
  exact mul_le_mul' le_rfl (by rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (b q hq))

theorem denominator_bound :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State, Integrable (M.kernelAt l N v w) M.geometry ∧
      (∫ q,‖M.kernelAt l N v w q‖ ∂M.geometry)≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,h,b⟩:=M.amplitude_bound l N
  refine ⟨D,h,fun v w=>⟨(b v w).1.const_mul _,?_⟩⟩
  simp only [kernelAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg M.decay_pos.le,integral_const_mul]
  exact (mul_le_of_le_one_left (integral_nonneg (fun _=>norm_nonneg _)) M.decay_le).trans (b v w).2

theorem denominator_value (v : State) :
    (∫ q,M.kernelAt l N v v q ∂M.geometry)=(M.decay:ℂ)*M.pairing l N v v :=
  integral_const_mul ..

theorem denominator_real (v : State) :
    0≤(∫ q,M.kernelAt l N v v q ∂M.geometry).re ∧
    (∫ q,M.kernelAt l N v v q ∂M.geometry).im=0 := by
  rw [M.denominator_value,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    (M.vacuum_comparison l N v).2.2,mul_zero]
  exact ⟨mul_nonneg M.decay_pos.le (M.diagonal_nn l N v),rfl⟩

theorem denominator_strict {v : State} (h : v≠0) :
    0<(∫ q,M.kernelAt l N v v q ∂M.geometry).re := by
  rw [M.denominator_value,Complex.re_ofReal_mul]
  exact mul_pos M.decay_pos (M.strict_diagonal l N h).1

end Model

end UV.OpticalMoment

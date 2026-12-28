import UV.OpticalEndpointCircleTransfer
import UV.OpticalEndpointRotorJoint

/-! One determinant at the common static twist, and one integrable exponential price independent of the sampled holonomy. -/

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

variable (l : ℤ) (N : ℕ)
open scoped Classical

theorem varying_kernel {Ω : Type} [MeasurableSpace Ω] {q : Ω→M.History} {y : Ω→Spatial}
    (hq : Measurable q) (hy : Measurable y) (v w : State) :
    Measurable (fun a=>(M.placed (y a)).kernelAt l N v w (q a)) := by
  have h := M.varying_relative_m hy N (p:=fun a=>(q a).1) (φ:=fun a=>M.shift l (q a)) hq.fst
    (M.phase_m l hq) (fun a=>M.shift_c l (q a)) (fun a=>M.shift_unit l (q a))
  exact (measurable_const (a:=(M.decay:ℂ))).mul ((((M.entrance_m v).comp hq).mul h).mul
    ((state_m w).comp ((M.end_m M.T).comp hq)))

theorem uniform_stock :
    ∃ C : ℝ, 0≤C ∧ ∀ y : Spatial,∀ q : M.History,M.inside q.1→
      ‖(M.placed y).stock l N q‖≤exp (C*M.B q.1) := by
  obtain ⟨C,h,b⟩:=M.uniform_determinant_band N
  refine ⟨C,h,fun y q hq=>?_⟩
  rw [stock,relative,if_pos (show (M.placed y).inside q.1 from hq)]
  exact (b y q.1 hq _ (M.shift_c l q) (M.shift_unit l q)).2

theorem uniform_kernelAt_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ y : Spatial, ∀ v w : State,∀ q : M.History,M.inside q.1→
      ‖(M.placed y).kernelAt l N v w q‖ₑ≤M.mass v w q*ENNReal.ofReal (exp (C*M.B q.1)) := by
  obtain ⟨C,h,b⟩:=M.uniform_stock l N
  refine ⟨C,h,fun y v w q hq=>?_⟩
  rw [kernelAt,enorm_mul]
  have a : ‖(M.decay:ℂ)‖ₑ≤1 := by
    rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg M.decay_pos.le,ENNReal.ofReal_le_one]
    exact M.decay_le
  refine (mul_le_of_le_one_left' a).trans ?_
  rw [amplitude,halfAmp,entrance,if_pos rfl,enorm_mul,enorm_mul,←ofReal_norm (conj _),Complex.norm_conj,
    ofReal_norm,mass,mul_right_comm]
  exact mul_le_mul' le_rfl (by rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (b y q hq))

end Model

end UV.OpticalMoment

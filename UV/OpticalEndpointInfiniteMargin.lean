import UV.OpticalEndpointInfinitePlan
import UV.OpticalEndpointInteriorConclusion

/-! Only a proof majorant is enlarged. The physical exponents stay fixed. The unused part of the subcritical interval is divided over finitely many marks. -/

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


def spare := (2-M.E.detPower)/2

theorem spare_pos : 0<M.spare := by
  have b : M.E.detPower<2:=M.E.sub
  unfold spare;linarith

theorem scale_nonnegative : 0≤M.E.detPower := M.E.powers.2.2.2.2.2

theorem spare_le : M.spare≤1 := by
  unfold spare;linarith [M.scale_nonnegative]

def nextAlpha := M.E.α+2*M.spare/(3+2*(M.E.b:ℝ))

theorem next_above : M.E.α<M.nextAlpha := by
  have s:=M.spare_pos
  unfold nextAlpha
  exact lt_add_of_pos_right _ (by positivity)

theorem next_power : (3+2*(M.E.b:ℝ))*M.nextAlpha/2=M.E.detPower+M.spare := by
  have d : (3+2*(M.E.b:ℝ))≠0:=by positivity
  unfold nextAlpha Exponents.detPower
  field_simp

def widened : Model :=
  { M with E:={M.E with α:=M.nextAlpha
                        ha:=M.E.ha.trans M.next_above
                        close:=by
                          have c : M.E.γ≤M.E.α/2:=M.E.close
                          change M.E.γ≤M.nextAlpha/2
                          linarith [M.next_above]
                        sub:=by
                          change (3+2*(M.E.b:ℝ))*M.nextAlpha/2<2
                          rw [M.next_power]
                          unfold spare
                          have e : M.E.detPower<2:=M.E.sub
                          linarith} }

theorem wider_power : M.widened.E.detPower=M.E.detPower+M.spare := M.next_power

def slice (N : ℕ) := M.spare/(4*(N+1))

theorem slice_pos (N : ℕ) : 0<M.slice N := div_pos M.spare_pos (by positivity)

theorem slice_le (N : ℕ) : M.slice N≤1 := by
  apply (div_le_iff₀ (by positivity: (0:ℝ)<4*((N:ℝ)+1))).mpr
  linarith [M.spare_le,Nat.cast_nonneg (α:=ℝ) N]

theorem slices_fit (N d : ℕ) (hd : d≤4*N) : (d:ℝ)*M.slice N≤M.spare := by
  rw [slice,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  have a : (d:ℝ)≤4*N := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_left (by linarith) M.spare_pos.le

theorem width_exponent : M.E.γ≤1 := by
  have p : M.E.γ≤M.E.α/2:=M.E.close
  have b : (3+2*(M.E.b:ℝ))*M.E.α/2<2:=M.E.sub
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M.E.b) M.E.ha.le]

end Model

end UV.OpticalMoment

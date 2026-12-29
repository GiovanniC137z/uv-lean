import UV.OpticalEndpointBundleModulus

/-! A measurable envelope, simultaneous in the two endpoints of a scalar mark on any lifted chord. The spatial zero mode is deleted before any bound. -/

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


open Hopping Hopping.Window Gap Magnetic

variable (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤)

def deepScalar (n:ℕ) (z:Photon) :=
  if z.1=0 then (0:ℝ≥0∞) else
    covers (M.opticalWindow p hp h z.1) n z.2 * ENNReal.ofReal ((‖M.momentum z.1‖^2)⁻¹)

theorem deep_bound (n:ℕ) (z:Photon) {t:ℝ} (a:t∈Icc 0 M.T) :
    ENNReal.ofReal (M.coulomb p t z^2)≤M.deepScalar p hp h n z := by
  unfold coulomb deepScalar
  split
  · simp
  rw [div_pow,div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),M.optical_end p hp h z a]
  exact mul_le_mul' (cover_estimate M.ht _ n a _) le_rfl

theorem deepScalar_m (n:ℕ) : Measurable (M.deepScalar p hp h n) := by
  apply measurable_from_prod_countable_right
  intro k
  by_cases e:k=0
  · simp only [deepScalar,if_pos e]
    exact measurable_const
  simp only [deepScalar,if_neg e]
  exact (covers_m _ _).mul_const _

theorem signal_cost {k:Site} (e:k≠0) :
    ENNReal.ofReal (signal (M.opticalWindow p hp h k))*ENNReal.ofReal ((‖M.momentum k‖^2)⁻¹)≤
      ENNReal.ofReal (2*π) * ∫⁻ s,M.row p k s ∂M.slab := by
  let a:=M.opticalWindow p hp h k
  refine le_trans ?_ (M.primitive_square p (right_mem_Icc.mpr M.ht.le) k)
  obtain ⟨i,l⟩:=interval_parseval M.ht a.f a.c.measurable a.B a.b
  simp only [coulomb,if_neg e,div_pow,M.optical_end p hp h _
    (right_mem_Icc.mpr M.ht.le)]
  simp only [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _=>sq_nonneg _),l]
  exact le_rfl

def topTail (n:ℕ) :=
  highC*M.T*(M.timeSlots.peakPrice p)^2*(1/2:ℝ)^n

theorem topTail_nn (n:ℕ) : 0≤M.topTail p n := by
  have c:=high_nn
  have u:=M.ht
  unfold topTail
  positivity

theorem deep_row (n:ℕ) (k:Site) :
    (∫⁻ ν:ℝ,M.deepScalar p hp h n (k,ν)) ≤
      ENNReal.ofReal (50*(n:ℝ)^2)*(ENNReal.ofReal (2*π)*(∫⁻ s,M.row p k s ∂M.slab))+
        ENNReal.ofReal (M.topTail p n)*M.timeSlots.uniformRow p k := by
  by_cases e:k=0
  · simp [deepScalar,e]
  simp only [deepScalar,if_neg e]
  rw [lintegral_mul_const _ (covers_m _ _)]
  refine (mul_le_mul' (covers_cost M.ht _ n) le_rfl).trans ?_
  have c:=high_nn
  have u:=M.ht
  have v:=signal_nn (M.opticalWindow p hp h k)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),add_mul,
    ENNReal.ofReal_mul (p:=50*(n:ℝ)^2) (by positivity),mul_assoc]
  refine add_le_add (mul_le_mul' le_rfl (M.signal_cost p hp h e)) ?_
  rw [uniformRow,if_neg e,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (M.topTail_nn p n)]
  apply le_of_eq
  congr 1
  dsimp only [opticalWindow,waveLimit,topTail,Model.timeSlots,Model.momentum]
  rw [mul_pow,←exp_nat_mul]
  push_cast
  ring_nf

end Model

end UV.OpticalMoment

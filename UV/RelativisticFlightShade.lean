import UV.RelativisticFlightTail

/-! Simultaneous transverse majorant for all flight intervals. A mark receives the square root of its full positive Maxwell covariance. The high-frequency scale is determined entirely by the radial trajectory. -/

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

def shade (P:M.Path):=M.leaf (M.levelCount P+1)
theorem shade_pos (P:M.Path):0<M.shade P:=M.leaf_pos _
theorem shade_le (P:M.Path) (hp:M.inside P) {t:ℝ} (ht:t∈Icc 0 M.T):
    2*M.shade P≤M.aperture P t:=by
  have b:=P.property t ht
  have v:(P.val t)⁻¹≤(2:ℝ)^M.levelCount P:=(peak_controls M.ht P ht).trans (M.level_ge P)
  rw [shade,leaf,pow_succ,mul_div_assoc',show 2*M.a/(2^M.levelCount P*2)=
    M.a*(2^M.levelCount P)⁻¹ by field_simp]
  exact (mul_le_mul_of_nonneg_left ((inv_le_comm₀ (by positivity) b).mpr v)
    M.ha.le).trans (M.width_low b (hp t ht))

def sky (P:M.Path) (z:Photon):=exp (-(M.shade P*‖M.momentum z.1‖))/L (M.momentum z.1)*√(M.lineT z)
theorem sky_nn (P:M.Path) (z:Photon):0≤M.sky P z:=by
  have a:=L_pos (M.momentum z.1)
  unfold sky;positivity

theorem sky_scale (P:M.Path) (p:S):
    ∃ j∈Finset.range (M.levelCount P+1+1),exp (-(M.shade P*‖p‖))/L p≤
      exp M.a*(2*M.leaf j/M.a)*exp (-(M.leaf j*‖p‖)):=by
  have a:=M.ha
  have b:=L_pos p
  have r:M.a/L p≤M.a:=div_le_self a.le (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨j,v,l,q⟩:=M.scales (max_le (M.leaf_le (M.levelCount P+1)) r)
    (le_max_left ..)
  refine ⟨j,v,?_⟩
  have o:1/L p≤2*M.leaf j/M.a:=by
    rw [div_le_div_iff₀ b a,one_mul]
    exact (div_le_iff₀ b).mp ((le_max_right ..).trans q)
  change M.leaf j ≤ max (M.shade P) (M.a/L p) at l
  have t:M.leaf j*‖p‖≤M.shade P*‖p‖+M.a:=by
    rcases le_total (M.a/L p) (M.shade P) with c|c
    · rw [max_eq_left c] at l
      exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (le_add_of_nonneg_right a.le)
    rw [max_eq_right c] at l
    have z:=M.shade_pos P
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg z.le (norm_nonneg _)))
    exact (mul_le_mul_of_nonneg_left (show ‖p‖≤L p from le_add_of_nonneg_left zero_le_one)
      (M.leaf_pos _).le).trans ((le_div_iff₀ b).mp l)
  rw [div_eq_mul_one_div,mul_right_comm (exp _),←exp_add]
  exact mul_le_mul (exp_le_exp.mpr (by linarith)) o (by positivity) (exp_pos _).le

theorem sky_bound (P:M.Path) (z:Photon):
    ENNReal.ofReal (M.sky P z^2)≤
    ENNReal.ofReal (exp M.a^2)*M.depthCover (M.levelCount P+1) z:=by
  obtain ⟨j,v,h⟩:=M.sky_scale P (M.momentum z.1)
  refine le_trans ?_ (mul_le_mul' le_rfl (Finset.single_le_sum
    (f:=fun j=>M.transverseCell j z) (fun _ _=>bot_le) v))
  have p:=L_pos (M.momentum z.1)
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (M.sky_nn P z)
    (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)) 2)).trans_eq ?_
  change _ = _ * M.transverseCell j z
  rw [transverseCell,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (M.lineT_nn z),←exp_nat_mul (-(M.leaf j*‖M.momentum z.1‖))]
  by_cases z0:z.1=0
  · simp [lineT,orderedTorusTransverse,z0]
  simp only [lineT,orderedTorusTransverse,if_neg z0,momentum]
  push_cast
  ring_nf

end Model

end UV.OpticalMoment

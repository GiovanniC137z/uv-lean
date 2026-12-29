import UV.OpticalEndpointBundleLevels

/-! A pathwise interval estimate with a freely chosen crossover frequency. Below it, one pays the actual L² time mass. The high-frequency cost decays geometrically. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


open Gap Hopping.Window UV.MovingChargedDepth
variable {T:ℝ} (ht:0<T) (d:Data T)

def covers (n:ℕ) (ν:ℝ) :=
  ENNReal.ofReal (2*((5*n:ℕ):ℝ))*ENNReal.ofReal (pool d (5*n) ν) +
    ENNReal.ofReal 2 * box d n ν + ∑' m,band d (n+m) ν

theorem covers_m (n:ℕ) : Measurable (covers d n) :=
  ((measurable_const.mul (pool_m d _).ennreal_ofReal).add
    (measurable_const.mul (box_m d _))).add (Measurable.ennreal_tsum (fun _=>band_m d _))

include ht
theorem within_window {i n:ℕ} (h:i≤n) : radius T i≤radius T n := by
  rw [radius,radius]
  apply (inv_le_inv₀ (narrow ht i).1 (narrow ht n).1).mpr
  exact div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem cover_estimate (n:ℕ) {t:ℝ} (a:t∈Icc 0 T) (ν:ℝ) :
    ENNReal.ofReal (‖intervalAmplitude 0 t d.f ν‖^2)≤covers d n ν := by
  unfold covers
  by_cases u:ν∈Icc (-(radius T n)) (radius T n)
  · apply le_add_right
    obtain ⟨i,l,r⟩:=grid_cover a (5*n)
    have e:|t-grid T (5*n) i|≤mesh T n := by
      rw [abs_of_nonneg (sub_nonneg.mpr r.1),large_step,←grid_length T (5*n) i]
      exact sub_le_sub r.2 le_rfl
    have y:=(point_near d.c d.b ν (grid T (5*n) i) t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left e d.nn))
    rw [box,indicator_of_mem u,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by norm_num: (0:ℝ)≤2),
      ←ENNReal.ofReal_add (mul_nonneg (by positivity) (pool_nn d _ _)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ (norm_nonneg _) y 2).trans ?_
    nlinarith only [prefix_bound d (5*n) l ν,
      sq_nonneg (‖intervalAmplitude 0 (grid T (5*n) i) d.f ν‖-d.B*mesh T n)]
  apply le_add_left
  rcases shell ht ν with l|⟨k,h⟩
  · exfalso
    apply u
    exact abs_le.mp (l.trans (by simpa [radius,delta] using within_window ht (Nat.zero_le n)))
  have v:n≤k:=by
    by_contra! g
    exact u ((Icc_subset_Icc (neg_le_neg (within_window ht g.le)) (within_window ht g.le))
      (in_radius h ht))
  refine le_trans ?_ (ENNReal.le_tsum (k-n))
  rw [Nat.add_sub_of_le v]
  obtain ⟨i,c,b⟩:=stencil ht d a h
  refine (ENNReal.ofReal_le_ofReal b).trans ?_
  rw [band,box,indicator_of_mem (in_radius h ht),ENNReal.ofReal_add (mul_nonneg largeC_nn
      (sq_nonneg _)) (mul_nonneg smallC_nn (show 0≤fluctuation d k i ν from sq_nonneg _)),
    ENNReal.ofReal_mul largeC_nn,ENNReal.ofReal_mul smallC_nn]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (Finset.single_le_sum
    (f:=fun j=>ENNReal.ofReal (fluctuation d k j ν)) (fun _ _=>bot_le) c))


end Magnetic

end UV.OpticalMoment

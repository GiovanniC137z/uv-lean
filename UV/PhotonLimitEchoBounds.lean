import UV.PhotonLimitEcho

/-! The dimensionless cosine covariance is uniformly bounded. Its time increments obey the Maxwell square-root estimate at each physical frequency. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
namespace TimeLimit
variable {S:Cell} (D:S.TimeLimit)

variable {δ:ℝ} (h:Maxwell D.P δ D.A) (e:δ<1)
include h e
theorem mode_size (k:Mode) (v:Spatial) (t:ℝ):
    √(freq S.R k)*‖D.A (S.pair k t v)‖≤slope δ*‖v‖:=by
  have p:=freq_pos S.pos k
  have z:=slope_pos e
  refine (mul_le_mul_of_nonneg_left (h.le e _) (sqrt_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ z.le
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,sq_sqrt p.le,pair_norm,mul_div_cancel₀ _ p.ne']
  exact pow_le_pow_left₀ (norm_nonneg _) (trans_le _ _) _

theorem echo_abs (k:Mode) (v w:Spatial) (t:ℝ):
    |S.echo D.A k v w t|≤slope δ*‖v‖*(slope δ*‖w‖):=by
  have p:=freq_pos S.pos k
  have z:=slope_pos e
  rw [echo,abs_mul,abs_of_pos p]
  apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) p.le).trans
  rw [←Real.mul_self_sqrt p.le,mul_mul_mul_comm]
  exact mul_le_mul (D.mode_size h e k v t) (D.mode_size h e k w 0) (by positivity) (by positivity)

omit h e in
theorem difference (S:Cell) (k:Mode) (v:Spatial) (t s:ℝ):
    ‖S.pair k t v-S.pair k s v‖≤√2*‖v‖*√|t-s|:=by
  have pk:=freq_pos S.pos k
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,pair_norm,pair_norm,pair_inner,real_inner_self_eq_norm_sq,Spectral.base,
    mul_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt (abs_nonneg _)]
  have a:=pow_le_pow_left₀ (norm_nonneg _) (trans_le (p S.R k) v) 2
  change ‖projection S.R k v‖^2≤‖v‖^2 at a
  have b:=Real.add_one_le_exp (-freq S.R k*|t-s|)
  rw [neg_mul] at b
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg ‖projection S.R k v‖),
    mul_le_mul_of_nonneg_right a (mul_nonneg pk.le (abs_nonneg (t-s)))]

end TimeLimit
end Cell
end UV.PhotonLimit

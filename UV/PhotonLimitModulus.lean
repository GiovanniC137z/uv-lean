import UV.PhotonLimitEchoBounds

/-! A common modulus for all reciprocal sites in a bounded momentum neighborhood. It also controls the entries of the full three-component matrix. -/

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
theorem modulated {K:ℝ} {k:Mode} (b:freq S.R k≤K) (v w:Spatial) (t s:ℝ):
    |S.echo D.A k v w t-S.echo D.A k v w s|≤
      (slope δ*(√2*‖v‖)*(slope δ*‖w‖)*√K)*√|t-s|:=by
  have a:=freq_pos S.pos k
  have r:=slope_pos e
  rw [echo,echo,←mul_sub,←inner_sub_left,←map_sub,abs_mul,abs_of_pos a]
  apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) a.le).trans
  have g:=D.mode_size h e k w 0
  have u:‖D.A (S.pair k t v-S.pair k s v)‖≤slope δ*(√2*‖v‖*√|t-s|):=
    (h.le e _).trans (mul_le_mul_of_nonneg_left (difference S k v t s) r.le)
  rw [←mul_self_sqrt a.le,mul_mul_mul_comm]
  refine (mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt b) u (norm_nonneg _) (sqrt_nonneg _))
    g (by positivity) (by positivity)).trans_eq ?_
  ring

end TimeLimit
end Cell
end UV.PhotonLimit

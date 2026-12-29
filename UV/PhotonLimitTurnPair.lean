import UV.PhotonLimitPair

/-! Finite packets at arbitrary translated spatial points remain on the same side of the time cut. The even spatial translate acts by the paired cosine. -/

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
variable (S:Cell)

variable (k:Mode) (x:Spatial) (v:Spatial)

theorem rotary_row (t:ℝ):
    S.rotateProbe x (S.row k true t v)=
      (Vacuum.harmonic S.R k x).re • S.row k true t v+
      (Vacuum.harmonic S.R k x).im • S.row k false t v:=by
  simp only [row_apply,map_sum,map_smul,rotary,Finset.smul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _=>by module

theorem turn_local (s:ℝ):
    S.Local (fun t=>S.rotateProbe x (S.row k true (t+s) v)):=by
  simp only [rotary_row]
  exact ((S.row_local ..).smul _).add ((S.row_local ..).smul _)
theorem turn_paired {t:ℝ} (p:0≤t):
    S.Paired (S.rotateProbe x (S.row k true (-t) v)) (S.rotateProbe x (S.row k true t v)):=by
  simp only [rotary_row]
  exact ((S.row_pair _ _ _ p).smul _).add ((S.row_pair _ _ _ p).smul _)

def spot (t:ℝ):=S.rotateProbe x (S.pair k t v)

theorem spot_local (s:ℝ):S.Local (fun t=>S.spot k x v (t+s)):=by
  simp only [spot,pair_def,map_add]
  exact (S.turn_local ..).add (S.turn_local ..)
theorem spot_paired {t:ℝ} (p:0≤t):
    S.Paired (S.spot k x v (-t)) (S.spot k x v t):=by
  simp only [spot,pair_def,map_add]
  exact (S.turn_paired _ _ _ p).add (S.turn_paired _ _ _ p)

theorem even_spot (t:ℝ):S.spot k x v t+S.spot k (-x) v t=
    (2*(Vacuum.harmonic S.R k x).re) • S.pair k t v:=by
  simp only [spot,pair_def,map_add,rotary_row,phase_neg,phase_rev,Complex.conj_re,Complex.conj_im]
  module

theorem spot_add (y:Spatial) (t:ℝ):
    S.rotateProbe y (S.spot k x v t)=S.spot k (y+x) v t:=S.turn_add y x _
theorem spot_zero (t:ℝ):S.spot k 0 v t=S.pair k t v:=S.turn_zero _


end Cell
end UV.PhotonLimit

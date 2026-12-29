import UV.PhotonLimitCancel

/-! Cosine and sine coordinates at a fixed signed mode. Their norms agree because the two sign labels are distinct and the axes are orthogonal. -/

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
open Family Mesh
variable (S:Cell) (k:Mode) (v:Spatial)
set_option synthInstance.maxHeartbeats 130000


def oddPart (t:ℝ):=S.row k false t (projection S.R k v)-S.row (rev k) false t (projection S.R k v)
theorem odd_ct:Continuous (S.oddPart k v):=(S.row_cont ..).sub (S.row_cont ..)
theorem odd_size (t:ℝ):‖S.oddPart k v t‖≤‖v‖*√S.R:=by
  have r:‖S.oddPart k v t‖^2=‖S.pair k t v‖^2:=by
    have a:=distinct k
    simp only [←real_inner_self_eq_norm_sq]
    simp [oddPart,pair_def,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      rows,a,Ne.symm a]
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp r]
  exact S.pair_size v t k

def plane (x:Event):=S.spot k x.2 v x.1
theorem plane_eq (x:Event):
    S.plane k v x=cos ⟪p S.R k,x.2⟫ • S.pair k x.1 v+sin ⟪p S.R k,x.2⟫ • S.oddPart k v x.1:=by
  have a:(Vacuum.harmonic S.R k x.2).re=cos ⟪p S.R k,x.2⟫:=by
    rw [Vacuum.harmonic,spatialWave,mul_comm,Complex.exp_ofReal_mul_I_re]
  have b:(Vacuum.harmonic S.R k x.2).im=sin ⟪p S.R k,x.2⟫:=by
    rw [Vacuum.harmonic,spatialWave,mul_comm,Complex.exp_ofReal_mul_I_im]
  simp only [plane,spot,pair_def,oddPart,map_add,rotary_row,phase_rev,Complex.conj_re,Complex.conj_im,a,b]
  module

theorem plane_ct:Continuous (S.plane k v):=by
  unfold plane
  change Continuous (fun x:Event=>S.plane k v x)
  simp_rw [plane_eq]
  exact ((Real.continuous_cos.comp (continuous_const.inner continuous_snd)).smul ((S.pair_ct _ _).comp continuous_fst)).add
    ((Real.continuous_sin.comp (continuous_const.inner continuous_snd)).smul ((S.odd_ct _ _).comp continuous_fst))

theorem plane_size (x:Event):‖S.plane k v x‖≤‖v‖*√S.R:=by
  rw [plane,spot,LinearIsometry.norm_map]
  exact S.pair_size v _ k


end Cell
end UV.PhotonLimit

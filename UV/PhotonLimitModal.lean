import UV.PhotonLimitQuadrature

/-! For each mode the unweighted physical smearing agrees with the auxiliary construction. Arbitrary dual vectors of the free input space detect the equality. -/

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


def modeRead (f:Profile):Input:=∫ x,f x • S.plane k v x
theorem mode_int (f:Profile):Integrable (fun x=>f x • S.plane k v x):=by
  refine ((f.integrable (μ:=volume)).norm.mul_const (‖v‖*√S.R)).mono'
    (f.continuous.smul (S.plane_ct _ _)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (S.plane_size ..) (norm_nonneg _)

def cosineData (w:Input):Envelope where
  k t:=⟪w,S.pair k t v⟫
  ct:=continuous_const.inner (S.pair_ct _ _)
  bound:=⟨‖w‖*(‖v‖*√S.R),fun _=>(abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (S.pair_size ..) (norm_nonneg _))⟩
def sineData (w:Input):Envelope where
  k t:=⟪w,S.oddPart k v t⟫
  ct:=continuous_const.inner (S.odd_ct _ _)
  bound:=⟨‖w‖*(‖v‖*√S.R),fun _=>(abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (S.odd_size ..) (norm_nonneg _))⟩

theorem mode_pair (f:Profile) (w:Input):
    ⟪w,S.modeRead k v f⟫=(S.cosineData k v w).listen (p S.R k) 0 f+
      (S.sineData k v w).listen (p S.R k) (-(π/2)) f:=by
  rw [modeRead,←integral_inner (S.mode_int k v f),Envelope.listen,Envelope.listen,
    ←integral_add ((S.cosineData k v w).tone_int ..) ((S.sineData k v w).tone_int ..)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [real_inner_smul_right,S.plane_eq,inner_add_right,Envelope.tone,cosineData,sineData,add_zero,
    ←sub_eq_add_neg,Real.cos_sub_pi_div_two]
  ring

theorem mode_exact (f:Profile):
    smooth (p S.R k) • S.modeRead k v (restore f)=S.modeRead k v f:=by
  apply ext_inner_left ℝ
  intro w
  rw [real_inner_smul_right,mode_pair,mul_add,Envelope.cancel,Envelope.cancel,mode_pair]

end Cell
end UV.PhotonLimit

import UV.PhotonLimitEcho
import UV.PhotonLimitMeshWeight

/-! Time-zero spatial measurements smoothed by the inverse of the cube of one minus the spatial Laplacian. Translations, the missing zero mode, and the two signs are explicit. -/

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


open Mesh UV.OpticalMoment.Model.Tower
def factor (S:Cell) (k:Mode):=unitMass S.R*smooth (p S.R k)/2

theorem factor_rev (S:Cell) (k:Mode):S.factor (rev k)=S.factor k:=by
  simp [factor,smooth,rev_p]
theorem factor_pos (S:Cell) (k:Mode):0<S.factor k:=by
  have u:=vol_pos S.pos
  unfold factor unitMass smooth;positivity

theorem factor_sum (S:Cell):Summable S.factor:=by
  have h:Summable (fun i:Site=>Grid.shell 4 (mark S.R i)):=
    (Grid.clipped (positive S.pos) 0 (by norm_num:((3:ℕ):ℝ)<4)).1
  have u:Summable (fun k:Mode=>Grid.shell 4 (p S.R k)):=by
    simpa only [Function.comp_def,mark_mode] using h.subtype (fun i=>i≠0)
  have p:0<unitMass S.R:=by have :=vol_pos S.pos;unfold unitMass;positivity
  refine Summable.of_nonneg_of_le (fun i=>(S.factor_pos i).le) ?_
    (((u.mul_left 4).mul_left (unitMass S.R)).div_const 2)
  intro i
  rw [factor,←shell_id]
  gcongr
  exact smooth_le _

variable (S:Cell) (x v:Spatial) (t:ℝ)
def signal (k:Mode):=S.factor k • S.spot k x v t
def sensor:=∑' k,S.signal x v t k

theorem pair_size (k:Mode):‖S.pair k t v‖≤‖v‖*√S.R:=by
  have :=S.pos
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤‖v‖*√S.R)).mp
  rw [pair_norm,mul_pow,Real.sq_sqrt this.le,div_eq_mul_inv]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (trans_le (p S.R k) v) _)
    (by simpa only [one_div] using freq_inv S.pos k) (by unfold freq;positivity) (sq_nonneg _)

theorem signal_sum:Summable (S.signal x v t):=by
  refine Summable.of_norm_bounded (S.factor_sum.mul_right (‖v‖*√S.R)) fun k=>?_
  rw [signal,norm_smul,spot,LinearIsometry.norm_map,Real.norm_of_nonneg (S.factor_pos k).le]
  exact mul_le_mul_of_nonneg_left (S.pair_size v t k) (S.factor_pos _).le


end Cell
end UV.PhotonLimit

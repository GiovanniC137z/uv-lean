import UV.PhotonLimitBoundaryLimit

/-! The same empty-end estimate applies to slab expectations normalized by the original partition function at the actual slab length. -/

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

open Sew
def insert (b:Bool) (A:Face S) (u v:ℝ):ℂ:=
  if b then S.char (width u v) (-(A.input true (splitTime u v)))
  else S.char (width v u) (A.input false (splitTime v u))

theorem insert_norm (b:Bool) (A:Face S) (u v:ℝ):‖S.insert b A u v‖≤1:=by
  unfold insert
  split <;> exact S.bound_char ..

theorem insert_eq (b:Bool) (A:Face S) (u v:ℝ):
    S.readSide b A u v=(S.gain u v:ℂ)*S.insert b A u v:=by
  cases b <;> simp [readSide,adjusted,Face.diff,Face.blank,insert,S.gain_symm v u]

theorem insert_near (b:Bool) (A:Face S) (a v:ℝ):
    Tendsto (fun x=>S.readSide b A (x+a) (x+v)-S.insert b A (x+a) (x+v))
      atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h:=((Complex.continuous_ofReal.tendsto 1).comp (S.gain_limit a v)).sub_const (1:ℂ)
  rw [Complex.ofReal_one,sub_self] at h
  refine squeeze_zero (fun _=>norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h)
  intro x
  simp only [Function.comp_apply,S.insert_eq]
  conv_lhs => rw [←sub_one_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (S.insert_norm ..)

theorem insert_shift (b:Bool) (A:Face S) (a d v:ℝ):
    Tendsto (fun x=>S.insert b A (x+a) (x+v)-S.insert b A (x+d) (x+v))
      atTop (𝓝 0):=by
  have l:=((S.vacuum_shift b A a d v).sub (S.insert_near b A a v)).add
    (S.insert_near b A d v)
  rw [sub_zero,add_zero] at l
  exact l.congr fun x=>by ring

end Cell
end UV.PhotonLimit

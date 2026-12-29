import UV.PhotonLimitFaces
import UV.PhotonLimitCov

/-! Reflection positivity of the covariance follows from the two reflected Weyl vectors consisting of a scaled packet and the empty observation. -/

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

open Spectral

theorem empty_char:D.char 0=1:=
  tendsto_nhds_unique (D.approach _) (tendsto_const_nhds.congr fun _=>(S.char_zero _).symm)

theorem blank_pair {x y:Input} (a:S.Paired x y) (h:ℝ):
    Law.second h (D.char (h • (x-y)))≤Law.second h (D.char (h • x))+Law.second h (D.char (h • (-y))):=by
  obtain ⟨A,rfl,rfl⟩:=a
  let f (i:Bool):=if i then A.times h else Face.blank S
  let w (i:Bool):ℂ:=if i then 1 else -1
  have q:=(D.reflect f w).1
  simp only [f,w,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,Face.times,Face.blank,
    Face.diff,sub_zero,zero_sub,D.empty_char,map_neg,map_one,neg_mul,mul_neg,one_mul,
    mul_one,neg_neg,Complex.add_re,Complex.neg_re,Complex.one_re] at q
  rw [Law.second,Law.second,Law.second,←add_div,smul_sub,smul_neg]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem reflected {x y:Input} (a:S.Paired x y):0≤D.cov x y:=by
  have w (v:Input):Tendsto (fun n=>Law.second (gap n) (D.char (gap n • v)))
      atTop (𝓝 (‖D.A v‖^2)):=by
    simp only [char,map_smul]
    exact D.P.second_limit _
  have b:=le_of_tendsto_of_tendsto (w (x-y)) ((w x).add (w (-y)))
    (Eventually.of_forall fun n=>D.blank_pair a (gap n))
  rw [map_sub,map_neg,norm_neg,norm_sub_sq_real] at b
  unfold cov
  linarith

end TimeLimit
end Cell
end UV.PhotonLimit

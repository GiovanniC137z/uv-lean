import UV.PhotonLimitReflectPair

/-! The reflected Weyl Gram form is Hermitian. Its real symmetry at second order gives the interchange identity for arbitrary left and right probes. -/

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

theorem exchange (A B:Face S):
    (D.char (A.diff B 0)).re=(D.char (B.diff A 0)).re:=by
  let F:Bool→Face S:=fun b=>if b then A else B
  have w (a b:ℂ):=((D.reflect F) (fun i=>if i then a else b)).2
  have l:=w 1 0
  have r:=w 0 1
  have q:=w Complex.I 1
  simp [F] at l r q
  linear_combination q-l-r

theorem exchange_sq {x y z w:Input} (b:S.Paired x y) (c:S.Paired z w):
    ‖D.A (x-w)‖^2=‖D.A (z-y)‖^2:=by
  obtain ⟨A,rfl,rfl⟩:=b
  obtain ⟨B,rfl,rfl⟩:=c
  have e (U V:Face S):Tendsto (fun n=>Law.second (gap n) (D.char ((U.times (gap n)).diff
      (V.times (gap n)) 0))) atTop (𝓝 (‖D.A (U.diff V 0)‖^2)):=by
    simp only [Face.diff,Face.times,←smul_sub,char,map_smul]
    exact D.P.second_limit _
  refine tendsto_nhds_unique (e A B) ((e B A).congr fun n=>?_)
  unfold Law.second
  rw [D.exchange]

theorem exchange_pair {x y z w:Input} (b:S.Paired x y) (c:S.Paired z w):
    D.cov x w=D.cov z y:=by
  have e:=D.exchange_sq b c
  have a:=D.exchange_sq b (Paired.zero S)
  have d:=D.exchange_sq c (Paired.zero S)
  simp only [sub_zero,zero_sub,map_neg,norm_neg] at a d
  rw [map_sub,map_sub,norm_sub_sq_real,norm_sub_sq_real] at e
  unfold cov
  linarith

end TimeLimit
end Cell
end UV.PhotonLimit

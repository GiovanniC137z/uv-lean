import UV.HeatBulkMoments

/-! The larger width and adjusted mass appear only in Schur bounds. The actual inverse continues to use width a and mass m. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop UV.BoundedHop
variable {R a M:ℝ} {hr:0<R}
variable {I:Type} {ε m n:ℝ} (P:Partition (frame hr) ε I)
    (ha:0<a) (hm:0<m) (hn:0<n) (e:ℝ) (hb:Spaced (frame hr))
    (hM:0≤M) (he:n=m/cushion a M)


include he in
theorem cost_eq (i j:I × Fin 4):
    factor P m i j * cushion a M=factor P n i j:=by
  rw [he]
  unfold factor
  rw [div_div_eq_mul_div]
  ring

include he ha hn hb in
theorem ceiling_entry (i j:I × Fin 4):
    factor P m i j * (cushion a M * ∑' w:Net (frame hr),
      liftSize (2*a) (path (P.pt i.1) (P.pt j.1) w))≤
       bare (chooseRates (2*a) hn) (mesh P) i j:=by
  rw [←mul_assoc,cost_eq P he]
  exact weighted_lifts P (by positivity) hn hb i j

include he hM ha hm hn hb in
theorem enlarged (y:V) (A:Connection (frame hr)):
    Sized (chooseRates (2*a) hn) (mesh P) (model P y e A.A a m):=by
  refine ⟨(sized P y ha e hm A hb).skew,?_⟩
  intro i j
  rw [model_entry P y e A,norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_pos P hm i j)]
  apply le_trans _ (ceiling_entry P ha hn hb he i j)
  apply mul_le_mul_of_nonneg_left _ (factor_pos P hm i j)
  rw [entry_sum _ ha,sample,sample,add_sub_add_right_eq_sub,←tsum_mul_left]
  have hh:= (lift_sum (frame hr) (show 0<2*a by positivity) (P.pt j.1-P.pt i.1)).mul_left (cushion a M)
  have ht (w:Net (frame hr)):= (lift_entry_le ha e A.A (P.pt i.1+y)
    (path (P.pt i.1) (P.pt j.1) w) i.2 j.2).trans (lift_room ha hM _).1
  have hs:=hh.of_nonneg_of_le (fun _=>norm_nonneg _) ht
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ht hh)

end Fluctuation
end UV.HeatBulk

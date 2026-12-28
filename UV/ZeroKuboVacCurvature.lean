import UV.ZeroKuboVacDifference

/-! The finite projected log density is continuous, bounded independently of the Gaussian coordinates and has a second-difference constant independent of the projection, the slab endpoints and the torus size. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {m σ g R a : ℝ}
    (hr : 0<R) (ha : 0<a) (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R)
    (L q : ℝ) (X Y : Coords s n)

theorem observed_cont (a : ℝ) {k : ℕ} (P : Path k) :
    Continuous (fun x : Coords s n => observed hr a x k P) := by
  simp only [observed,read,expand]
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

include hs hg hR
theorem projected_cont (a : ℝ) :
    Continuous (projectionLog (s:=s) (n:=n) hr m σ g a L q) := by
  have hc (k : ℕ) :
      Continuous (fun x : Coords s n => contribution m σ g R L q (observed hr a x k)) := by
    apply Continuous.div_const
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (fun P => |signed m σ g R P|)
    · exact Eventually.of_forall fun y => (real_meas m σ g R q
        (read_meas (fields hr a y) k)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => ae_of_all _ (real_le m σ g R q (observed hr a y k))
    · exact (absolute hs hg hR L (2*k+1)).1
    exact ae_of_all _ fun P =>
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (observed_cont hr a P)))).tendsto x
  exact (continuous_tsum hc ((price_sum hs hg hR).mul_left (capacity L R))
    (fun k x => cycle_le hs hg hR L q (read_meas (fields hr a x) k))).neg

theorem projected_bound (a : ℝ) :
    |projectionLog hr m σ g a L q X| ≤ radius m σ g R L :=
  log_abs hs hg hR L q (read_meas (fields hr a X))

include ha
theorem curvature {C : ℝ} (hC : (∑' k,price m σ g R k)≤C) :
    |projectionLog hr m σ g a L q (X+Y)+projectionLog hr m σ g a L q (X-Y)-
      2*projectionLog hr m σ g a L q X| ≤ (52192*C)*q^2*total Y := by
  let c := fun x : Coords s n => fun k => contribution m σ g R L q (observed hr a x k)
  have hc (x) : Summable (c x) := series_sum hs hg hR L q (read_meas (fields hr a x))
  let d := fun k => c (X+Y) k + c (X-Y) k - 2*c X k
  have hd : Summable d := ((hc (X+Y)).add (hc (X-Y))).sub ((hc X).mul_left 2)
  have he : projectionLog hr m σ g a L q (X+Y)+projectionLog hr m σ g a L q (X-Y)-
      2*projectionLog hr m σ g a L q X = -(∑' k,d k) := by
    unfold d
    rw [((hc (X+Y)).add (hc (X-Y))).tsum_sub ((hc X).mul_left 2),
      (hc (X+Y)).tsum_add (hc (X-Y)),tsum_mul_left]
    unfold c projectionLog logAt
    ring
  rw [he,abs_neg,←Real.norm_eq_abs]
  have h := hd.norm.tsum_le_tsum (variation hr ha hs hg hR L q X Y)
    ((price_sum hs hg hR).mul_left _)
  apply (norm_tsum_le_tsum_norm hd.norm).trans
  apply h.trans
  rw [tsum_mul_left]
  have hy := total_nn Y
  exact (mul_le_mul_of_nonneg_left hC (by positivity : 0≤q^2*(52192*total Y))).trans_eq (by ring)

end UV.SlabPhoton.Vacuum

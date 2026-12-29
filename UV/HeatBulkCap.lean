import UV.HeatBulkPulse

/-! An envelope version of Fatou. It needs no measurability hypothesis on the approximating functions inside the bounds. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}


theorem cap {f:Ω→ℝ} {g w:ℕ→Ω→ℝ} (i:Integrable f μ)
    (t:∀ x,Tendsto (fun n=>g n x) atTop (𝓝 (f x)))
    (h:∀ n,Integrable (w n) μ)
    (d:∀ n,(∫ x,w n x ∂μ)≤p)
    (b:∀ n,∀ᵐ x ∂μ,|g n x|≤w n x):
    (∫ x,|f x| ∂μ)≤p:=by
  let k:=fun n x=>min |f x| (w n x)
  have z (n:ℕ):Integrable (k n) μ:=i.abs.inf (h n)
  have v (n:ℕ):(∫ x,k n x ∂μ)≤p:=
    (integral_mono (z n) (h n) fun _=>min_le_right ..).trans (d n)
  refine le_of_tendsto' (x:=atTop) ?_ v
  refine tendsto_integral_of_dominated_convergence (fun x=>|f x|)
    (fun n=>(z n).aestronglyMeasurable) i.abs ?_ ?_
  · intro n
    filter_upwards [b n] with x e
    unfold k
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) ((abs_nonneg _).trans e))]
    exact min_le_left ..
  filter_upwards [ae_all_iff.mpr b] with x e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n=>min |f x| |g n x|) atTop (𝓝 |f x|) by
      simpa only [min_self] using (tendsto_const_nhds (x:=|f x|)).min (t x).abs)
    tendsto_const_nhds
  · exact fun n=>min_le_min le_rfl (e n)
  · exact fun _=>min_le_left ..

end Fluctuation
end UV.HeatBulk

import UV.MagneticConversionClusterEnvelope

/-! Polynomial control of arbitrary boosts. A local occurrence reads one coordinate, with no independence assumption between occurrences. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

omit [DecidableEq ι] in
theorem boosted_tame (P:Depth) {d:ℕ} (g:0<d) (n:ℕ) (i:ι):
    Tame (fun t:S=>fun z:Sample ι=>(P.boosted n d ‖t‖ (z i):ℂ)):=by
  obtain ⟨C,k,p,h⟩:=P.uniform g n
  refine ⟨fun t=>?_,C,k,p,fun t r q x m=>?_⟩
  · unfold Depth.boosted Depth.attenuation Depth.w;fun_prop
  have l:‖x i‖≤r:=(norm_le_pi_norm _ _).trans m
  have u:=h _ (norm_nonneg t) r q
  constructor
  · rw [Complex.norm_real]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (u (x i) l).2
  intro y v
  have z:‖y i‖≤r:=(norm_le_pi_norm _ _).trans v
  rw [←Complex.ofReal_sub,Complex.norm_real]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i)
    (by positivity:0≤C*(1+r)^k))
  change _≤_*‖x i-y i‖
  have j (w:ℝ) (b:w∈Metric.closedBall (0:ℝ) r):‖w‖≤r:=by simpa using b
  exact (convex_closedBall (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
    (f:=P.boosted n d ‖t‖) (fun w b=>(u w (j w b)).1)
    (fun w b=>(le_add_of_nonneg_left (norm_nonneg _)).trans (u w (j w b)).2)
    (by simpa using z) (by simpa using l)


end Cluster
end UV.Conversion

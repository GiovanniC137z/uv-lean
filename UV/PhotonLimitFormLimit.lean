import UV.PhotonLimitBlendAlgebra

/-! Transfer all finite time matrices through the same positive averages. The weights can depend on the approximation index, never on the time or on the polarization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit


variable {r:ℕ→ℕ} (p:Tendsto r atTop atTop) (B:∀ n,Blend (r n))
  {I:Type} [Fintype I]
def probe (t:I→I→ℝ) (w:I→ℝ) (F:ℝ→ℝ):=∑ i,∑ j,w i*w j*F (t i j)

theorem probe_limit {F:ℕ→ℝ→ℝ} {G:ℝ→ℝ} (t:I→I→ℝ) (w:I→ℝ)
    (h:∀ s,Tendsto (fun n=>(B n).avg (fun i=>F i s)) atTop (𝓝 (G s))):
    Tendsto (fun n=>(B n).avg (fun i=>probe t w (F i))) atTop (𝓝 (probe t w G)):=by
  simp only [probe,Blend.sum,Blend.lin]
  exact tendsto_finset_sum _ fun i _=>tendsto_finset_sum _ fun j _=>
    (h _).const_mul _

include p
theorem preserve_nonneg {F:ℕ→ℝ} {a:ℝ} (h:Tendsto (fun n=>(B n).avg F) atTop (𝓝 a))
    (l:∀ᶠ n in atTop,0≤F n):0≤a:=by
  apply ge_of_tendsto h
  simpa only [Blend.constant] using Blend.preserves p B (f:=fun _=>0) (g:=F) l

theorem avg_limit {f:ℕ→ℝ} {a:ℝ} (h:Tendsto f atTop (𝓝 a)):
    Tendsto (fun n=>(B n).avg f) atTop (𝓝 a):=by
  refine Metric.tendsto_nhds.mpr fun ε e=>?_
  have g:∀ᶠ i in atTop,|f i-a|≤ε/2:=by
    filter_upwards [Metric.tendsto_nhds.mp h (ε/2) (by linarith)] with n b
    exact (Real.dist_eq .. ▸ b.le)
  filter_upwards [Blend.bounded p B (f:=fun i=>f i-a) g] with n b
  rw [Blend.diff,Blend.constant] at b
  rw [Real.dist_eq]
  exact b.trans_lt (by linarith)

theorem preserve_range {F L:ℕ→ℝ} {a b:ℝ} (x y:ℝ)
    (h:Tendsto (fun n=>(B n).avg F) atTop (𝓝 a))
    (d:Tendsto L atTop (𝓝 b))
    (l:∀ᶠ n in atTop,x*L n≤F n ∧ F n≤y*L n):
    x*b≤a ∧ a≤y*b:=by
  have z:=(avg_limit p B d)
  constructor
  · apply le_of_tendsto_of_tendsto (z.const_mul x) h
    simpa only [Blend.lin] using Blend.preserves p B (f:=fun i=>x*L i) (g:=F) (l.mono fun _=>And.left)
  apply le_of_tendsto_of_tendsto h (z.const_mul y)
  simpa only [Blend.lin] using Blend.preserves p B (f:=F) (g:=fun i=>y*L i) (l.mono fun _=>And.right)

end ConvexLimit
end UV.PhotonLimit

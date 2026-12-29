import UV.HeatBulkMarginal

/-! The favorable side of the reciprocal comparison has no small-charge hypothesis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}
variable {I Ω:Type} [Fintype I] [MeasurableSpace Ω] {μ:Measure Ω} {X:Ω→I→ℝ}
  {F:(I→ℝ)→ℝ} (m:MeasurePreserving X μ (iid I)) (c:Continuous F)
  (b:∃ C:ℝ,∀ x,F x≤C) (u:I→ℝ)

theorem one_side (hv:BoundedLog V) (v:Cube n) {p:Cube n} (h:Anisotropic V p)
    (d:∀ i,0≤p i):dual (upperPrice p) v≤connected V v:=by
  refine le_of_mul_le_mul_right (le_of_tendsto_of_tendsto' (quadratic V v _)
    (product_ratio hv v) fun t=>?_) (sq_pos_of_pos (Z_pos hv v 0))
  exact div_le_div_of_nonneg_right (sub_le_sub (down hv v h d _) le_rfl) (sq_nonneg _)

variable {p:I→ℝ}
include m c b
theorem unconditional (h:Anisotropic F p) (d:∀ i,0≤p i):
    dual (upperPrice p) u≤(variance μ (fun z=>exp (F (X z))) (fun z=>pairing u (X z))):=by
  let j:=Fintype.equivFin I
  let T:=relabel j.symm
  have ht:Continuous T:=continuous_pi fun _=>continuous_apply _
  have he (x:I→ℝ):T (relabel j x)=x:=by ext;simp [T,relabel]
  have hv:BoundedLog (F ∘ T):=⟨c.comp ht,b.imp fun _ h x=>h (T x)⟩
  have v:Anisotropic (F ∘ T) (relabel j p):=by
    intro x y
    have a:metric p (T y)=metric (relabel j p) y:=by
      simpa [T,relabel,metric] using j.sum_comp (fun i=>p (j.symm i)*y i^2)
    rw [←a];exact h _ _
  have a:=one_side hv (relabel j u) v (fun i=>d _)
  rw [←projected_variance ((relabel_preserving j).comp m) hv] at a
  have hp (x:I→ℝ):probe (relabel j u) (relabel j x)=pairing u x:=
    j.symm.sum_comp (fun i=>u i*x i)
  have l:dual (upperPrice (relabel j p)) (relabel j u)=dual (upperPrice p) u:=
    j.symm.sum_comp (fun i=>u i^2/upperPrice p i)
  simpa only [Function.comp_apply,he,hp,l] using a

end Source
end UV.HeatBulk

import UV.PhotonLimitKernel
import UV.PhotonLimitFormLimit

/-! Every finite collection of real times and coefficients is admissible at each good momentum. The comparison survives against the projected Maxwell covariance. -/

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
open Parameters Mesh ConvexLimit
namespace Family
variable {P:Parameters} {C q:ℝ} {G:Family P C q}
namespace Average
variable (W:G.Average) {u:Spatial}

variable {I:Type} [Fintype I]
theorem quad (b:W.GoodPoint u) (v:Spatial) (t w:I→ℝ) (p:∀ i,0≤t i):
    0≤Spectral.quad (W.kernel u v v) t w 0:=by
  let f (i:ℕ) (s:ℝ):=G.tab i v v s u
  have g:=probe_limit W.B (F:=f) (fun i j=>t i+t j+0) w (W.approach b v v).2
  refine preserve_nonneg W.late W.B g ?_
  filter_upwards [near G b.1] with i r
  obtain ⟨k,_,e,_⟩:=r
  change 0≤Spectral.quad (f i) t w 0
  rw [show f i=(G.S i).echo (G.D i).A k v v from funext fun t=>e v v t]
  exact (G.D i).reflected_mode k v t w p

theorem core_limit (G:Family P C q) (a:u≠0) (v:Spatial) (t:ℝ):
    Tendsto (fun i=>core (snap (G.S i).R u) v v t) atTop (𝓝 (core u v v t)):=by
  have z:=(snap_limit u).comp G.large
  have b:=(trans_ct v a).tendsto.comp z
  exact (b.inner b).mul ((z.norm.neg.mul_const |t|).rexp)

theorem toe (b:W.GoodPoint u) (v:Spatial) (t w:I→ℝ):
    (1+δ C q)⁻¹*Spectral.toe (core u v v) t w≤Spectral.toe (W.kernel u v v) t w ∧
      Spectral.toe (W.kernel u v v) t w≤(1-δ C q)⁻¹*Spectral.toe (core u v v) t w:=by
  let f (i:ℕ) (s:ℝ):=G.tab i v v s u
  have h:=probe_limit W.B (F:=f) (fun i j=>t i-t j) w (W.approach b v v).2
  have a:Tendsto (fun n=>Spectral.toe (core (snap (G.S n).R u) v v) t w)
      atTop (𝓝 (Spectral.toe (core u v v) t w)):=
    tendsto_finset_sum _ fun i _=>tendsto_finset_sum _ fun j _=>
      (core_limit G b.1 v (t i-t j)).const_mul _
  refine preserve_range W.late W.B _ _ h a ?_
  filter_upwards [near G b.1] with i r
  obtain ⟨k,d,e,_⟩:=r
  rw [d,show f i=(G.S i).echo (G.D i).A k v v from funext fun t=>e v v t]
  exact (G.D i).mode_comparison (G.cmp i) G.small k v t w

end Average

end Family
end Cell
end UV.PhotonLimit

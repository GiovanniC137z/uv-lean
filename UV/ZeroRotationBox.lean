import UV.ZeroRotationLimit

/-! Transfer the full transverse block to the lattice, using only nonzero external reciprocal points, momentum conservation and the usual integer, proper routing. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

open UV.EuclideanLattice
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V] (G : HeatSewing h t V (Fin 2))

structure Mesh (k : ℕ → K) (d : ℕ → ℝ) : Prop where
  pos : ∀ n,0<d n
  le : ∀ n,d n≤1
  fine : Tendsto d atTop (𝓝 0)
  point : ∀ n,∃ j,k n=gridPoint (d n) j

structure Routing (k : ℕ → K) (d : ℕ → ℝ) (T : Fin t → Chord h →L[ℝ] K)
    (δ : ℕ → Fin t → K) : Prop where
  proper : ∀ i,T i≠0
  iso : Isotropic T
  offsets : Tendsto δ atTop (𝓝 0)
  conserves : ∀ n,G.Conserves ![k n,-k n] (HeatSewing.route T (δ n))
  lattice : ∀ n (j : Modes h) i,∃ b, HeatSewing.route T (δ n) i (grid (d n) j) = gridPoint (d n) b

variable {m a : ℝ} (hm : 0<m) (ha : 0<a) (e : ℝ)
  {T : Fin t → Chord h →L[ℝ] K} {k : ℕ → K} {d : ℕ → ℝ} {δ : ℕ → Fin t → K}

include hm ha

theorem torus_transverse {c : ℂ} (hc : scalarTest G a m e T c)
    (first : ∀ v,Fin (G.r v)) (B : Motion) (i j : Fin 4) (hi : i≠0) (hj : j≠0)
    (hk : Approach (frameUnit B 0) k) (hd : Mesh k d) (hr : Routing G k d T δ) :
    Tendsto (fun n => torusTensor G a m e (d n) B i j (k n) (HeatSewing.route T (δ n)) first)
      atTop (𝓝 ((wilsonTransverseEntry (frameUnit B i) (frameUnit B j)
        (frameUnit B 0).val:ℂ)*c)) := by
  have ht := continuum_transverse G hm ha e hr.proper hr.iso hc B i j hi hj k hk δ hr.offsets
  have hg : Tendsto (fun n => torusTensor G a m e (d n) B i j (k n) (HeatSewing.route T (δ n)) first -
      tensor G a m e B i j (k n) T (δ n)) atTop (𝓝 0) := by
    simp only [torusTensor,tensor,←Finset.sum_sub_distrib]
    have hzero : (𝓝 (0:ℂ)) = 𝓝 (∑ _ : Lab h t, ∑ _ : Lab h t,(0:ℂ)) := by simp
    rw [hzero]
    apply tendsto_finset_sum
    intro l _
    apply tendsto_finset_sum
    intro r _
    exact G.grid_comparison ha hm e (completeTest B i j l r) first k hk.soft d hd.pos
      hd.le hd.fine T hr.proper δ hr.offsets hk.ne hd.point hr.conserves hr.lattice
  simpa only [sub_add_cancel,zero_add] using hg.add ht

end UV.HeatRotation
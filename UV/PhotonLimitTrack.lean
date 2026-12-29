import UV.PhotonLimitWeyl

/-! Convergence of first and second moments and characteristic functions. Uniform approximation in mean square suffices for all three. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


structure Tracks {D:ℕ→Law} {P:Law} (u:∀ n,(D n).H) (x:P.H):Prop where
  avg:Tendsto (fun n=>(D n).mean (u n)) atTop (𝓝 (P.mean x))
  size:Tendsto (fun n=>‖u n‖) atTop (𝓝 ‖x‖)
  char:Tendsto (fun n=>(D n).weyl (u n)) atTop (𝓝 (P.weyl x))

variable {D:ℕ→Law} {P:Law} {u:∀ n,(D n).H} {x:P.H}

theorem Tracks.subsequence (h:Tracks u x) {r:ℕ→ℕ} (s:StrictMono r):
    Tracks (D:=D ∘ r) (fun i=>u (r i)) x:=
  ⟨h.avg.comp s.tendsto_atTop,h.size.comp s.tendsto_atTop,h.char.comp s.tendsto_atTop⟩

theorem by_approximation (h:∀ ε:ℝ,0<ε→∃ v:∀ n,(D n).H,∃ y:P.H,
    Tracks v y ∧ (∀ n,dist (u n) (v n)≤ε) ∧ dist x y≤ε):Tracks u x:=by
  constructor
  · refine approximate fun ε e=>?_
    obtain ⟨v,y,p,a,b⟩:=h ε e
    exact ⟨_,_,p.avg,fun n=>((D n).mean_dist ..).trans (a n),(P.mean_dist ..).trans b⟩
  · refine approximate fun ε e=>?_
    obtain ⟨v,y,p,a,b⟩:=h ε e
    exact ⟨_,_,p.size,fun n=>(dist_norm_norm_le ..).trans (a n),(dist_norm_norm_le ..).trans b⟩
  refine approximate fun ε e=>?_
  obtain ⟨v,y,p,a,b⟩:=h (ε/2) (by linarith)
  exact ⟨_,_,p.char,fun n=>((D n).weyl_dist ..).trans (by linarith [a n]),
    (P.weyl_dist ..).trans (by linarith)⟩

theorem transfer {v:∀ n,(D n).H} {y:P.H}
    (h:Tracks (D:=D) (fun n=>u n-v n) (x-y)):
    Tendsto (fun n=>dist (u n) (v n)) atTop (𝓝 (dist x y)):=by
  simp_rw [dist_eq_norm];exact h.size


end UV.PhotonLimit

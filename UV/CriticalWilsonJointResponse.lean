import UV.WilsonChargeSmoothFredholm

/-! Continuity of every real charge derivative as the source and the finite section vary together. The complex polynomial encodes only finitely many derivatives at the real base point. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000


open UV.WilsonCharge
open private moving_jet_derivatives from UV.WilsonChargeSmoothFredholm
variable {I J : Type} [DecidableEq I] {L : Filter J} [NeBot L]
    {s : J → Finset I} {f : J → ℝ → TraceKernel I} {g : ℝ → TraceKernel I}

theorem response_limit (cut : Tendsto s L atTop)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ContDiff ℝ ∞ g)
    (e : ℝ) (n : ℕ)
    (h : ∀ k, Tendsto (fun i => iteratedDeriv k (f i) e) L (𝓝 (iteratedDeriv k g e))) :
    Tendsto (fun i => iteratedDeriv n (restoredCut (s i) ∘ f i) e) L
      (𝓝 (iteratedDeriv n (restoredHS ∘ g) e)) := by
  have hj (z : ℂ) : Tendsto (fun p : J × ℂ => sourceTaylor (f p.1) e n p.2)
      (L ×ˢ 𝓝 z) (𝓝 (sourceTaylor g e n z)) := by
    unfold sourceTaylor
    exact tendsto_finset_sum _ fun k _ =>
      ((tendsto_snd.pow k).const_mul _).smul ((h k).comp tendsto_fst)
  have hr := (moving_jet_derivatives cut
    (fun i => source_taylor_holo (f i) e n) hj n).tendsto_at (a:=0) (mem_univ _)
  rw [(smooth_restored_weight hg).2.1 n]
  simp_rw [fun i => real_cut_jet (f i) (hf i) n (s i) e]
  exact hr

end UV.CriticalWilson.Simultaneous

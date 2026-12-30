import UV.MagneticLimit

/-! Uniformity on compact offset sets, plus a fixed-width strip of
nonzero response when the two large momenta nearly cancel. -/
noncomputable section
open Set Filter Bornology
open scoped Topology
namespace UV.MagneticReturn

theorem opposite_uniform {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn (fun k y => response k (-k+y)) ridgeValue (cobounded ℝ) S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra h
  have bad (n : ℕ) : ∃ k : ℝ, (n:ℝ) ≤ ‖k‖ ∧
      ∃ y ∈ S, ε ≤ dist (ridgeValue y) (response k (-k+y)) := by
    by_contra! h0
    apply h
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (n:ℝ))]
      with k hk using h0 k hk
  choose k bound y hy hdist using bad
  have hk : Tendsto k atTop (cobounded ℝ) :=
    tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono bound tendsto_natCast_atTop_atTop)
  obtain ⟨a,_,u,hu,ha⟩ := hS.tendsto_subseq hy
  have h1 := (ridge_cont.tendsto a).comp ha
  have h2 := limit_opposite (hk.comp hu.tendsto_atTop) ha
  have g := h1.dist h2
  rw [dist_self] at g
  have hx := g.eventually_lt_const hε
  obtain ⟨n,hn⟩ := hx.exists
  exact (hdist (u n)).not_gt hn

theorem opposite_strip :
    ∃ δ > (0:ℝ), ∃ R : ℝ, ∀ k l : ℝ, R ≤ |k| → |k+l| < δ →
      (2/153:ℝ) ≤ |response k l| := by
  have h := Metric.continuousAt_iff.mp (ridge_cont.continuousAt (x:=(0:ℝ)))
  obtain ⟨δ,hδ,he⟩ := h (2/153) (by norm_num)
  have hx := Metric.tendstoUniformlyOn_iff.mp
    (opposite_uniform (isCompact_Icc (a:= -δ) (b:=δ))) (2/153) (by norm_num)
  obtain ⟨R,_,hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hx
  refine ⟨δ,hδ,R,?_⟩
  intro k l hk e
  have h1 := @hR k (show R ≤ ‖k‖ by rwa [Real.norm_eq_abs]) (k+l)
    ⟨(abs_lt.mp e).1.le,(abs_lt.mp e).2.le⟩
  have h2 := he (show dist (k+l) 0 < δ by simpa only [Real.dist_eq,sub_zero] using e)
  rw [neg_add_cancel_left,Real.dist_eq,abs_lt] at h1
  rw [ridge_value_zero,Real.dist_eq,abs_lt] at h2
  linarith [neg_le_abs (response k l)]

end UV.MagneticReturn

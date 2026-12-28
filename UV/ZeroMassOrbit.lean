import UV.ZeroMassCharacter

/-! Strong continuity of the translation action and exact support of its frequency variables above the invariant threshold. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {gap : ℝ} (D : Massive E gap)

def Massive.signal (t : ℝ) : C(spectrum ℂ D.base,ℂ) :=
  ⟨_,(damp_each t).continuousOn.restrict⟩

omit [CompleteSpace E] in
theorem Massive.signal_cont : Continuous D.signal := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact damp_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem Massive.folded_cont : Continuous D.folded := by
  have he : D.folded = fun t => cfcL (R:=ℂ) D.base_star.isStarNormal (D.signal t) :=
    funext fun t => cfc_eq_cfcL D.base_star.isStarNormal (damp_each t).continuousOn
  rw [he]
  exact (cfcL (R:=ℂ) D.base_star.isStarNormal).continuous.comp D.signal_cont

theorem Massive.distance (t : ℝ) (x y : E) : dist (D.U t x) (D.U t y) = dist x y := by
  rw [dist_eq_norm,←map_sub,D.isometry,dist_eq_norm]

theorem Massive.orbit (x : E) : Continuous (fun t => D.U t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (D.base_dense x) (ε/3) (by positivity)
  have hc : Continuous (fun a => D.U a (D.base v)) := by
    simp_rw [D.core_action]
    exact D.folded_cont.clm_apply continuous_const
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto t) (ε/3) (by positivity)] with a ha
  have h := dist_triangle (D.U a x) (D.U a (D.base v)) (D.U t x)
  have h' := dist_triangle (D.U a (D.base v)) (D.U t (D.base v)) (D.U t x)
  rw [D.distance] at h h'
  rw [dist_comm] at hv
  change dist (D.U a x) (D.U t x) < ε
  rw [dist_comm x] at h
  linarith

theorem Massive.action_cont : Continuous (fun p : ℝ × E => D.U p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have h := ((D.orbit x).comp (continuous_fst : Continuous (Prod.fst : ℝ × E → ℝ))).tendsto (t,x)
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos hε),
    Metric.tendsto_nhds.mp (continuous_snd.tendsto (t,x)) _ (half_pos hε)] with p h₁ h₂
  refine (dist_triangle _ (D.U p.1 x) _).trans_lt ?_
  rw [D.distance]
  exact (add_lt_add h₂ h₁).trans_eq (add_halves ε)

theorem Massive.threshold (z : spectrum ℂ D.base) (hz : z.val ≠ 0) :
    Real.sqrt gap ≤ value z.val := by
  have h := spectrum.norm_le_norm_mul_of_mem z.property
  have he : ‖D.base‖ ≤ gap⁻¹ := by simpa only [add_zero] using D.opNorm (le_refl (0:ℝ))
  have hn : ‖z.val‖ ≤ gap⁻¹ :=
    h.trans ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans he)
  rw [value,←Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (by rwa [le_inv_comm₀ D.pos (norm_pos_iff.mpr hz)])

end UV.MassShell
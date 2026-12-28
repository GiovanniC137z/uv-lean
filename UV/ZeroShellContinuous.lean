import UV.ZeroShellBundle

/-! Strong continuity of isometries on the direct integral. Test against an arbitrary square-integrable packet first, then pass to norm convergence with the isometry identity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]

omit [InnerProductSpace ℂ E] [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem pairing_bound {μ : Measure X} (g f : Lp E 2 μ) :
    Integrable (fun x => ‖g x‖*‖f x‖) μ := by
  have hg := (Lp.memLp g).norm
  have hf := (Lp.memLp f).norm
  refine (hg.integrable_sq.add hf.integrable_sq).mono' (hg.1.mul hf.1) ?_
  filter_upwards with x
  change ‖‖g x‖*‖f x‖‖ ≤ ‖g x‖^2+‖f x‖^2
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (‖g x‖-‖f x‖)]

variable (μ : Measure X) {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
  (F : Z → Family X E) (hc : ∀ x u,Continuous (fun z => (F z).op x u))

include hc

theorem Family.weak (f g : Lp E 2 μ) :
    Continuous (fun z => ⟪g,(F z).lift μ f⟫_ℂ) := by
  simp_rw [Family.pairing]
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖g x‖*‖f x‖) _ _ (pairing_bound g f)
  · exact ae_of_all _ fun x => (continuous_const.inner (𝕜:=ℂ) (hc x (f x))).tendsto z
  · exact Eventually.of_forall fun y =>
      (Lp.memLp g).1.inner (𝕜:=ℂ) ((F y).mem μ f).1
  · refine Eventually.of_forall fun y => ae_of_all _ fun x => ?_
    exact (norm_inner_le_norm (𝕜:=ℂ) _ _).trans_eq (by rw [Family.norm])

theorem Family.strong_fixed (f : Lp E 2 μ) : Continuous (fun z => (F z).lift μ f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let g := (F z).lift μ f
  have hd : Continuous (fun y => dist g ((F y).lift μ f)^2) := by
    simp_rw [dist_eq_norm,norm_sub_sq (𝕜:=ℂ),LinearIsometry.norm_map]
    exact (continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp (Family.weak μ F hc f g)))).add continuous_const
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₀ : dist g ((F z).lift μ f)^2 < ε^2 := by simp [g,sq_pos_of_pos hε]
  filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h₀)] with y hy
  change dist g ((F y).lift μ f)^2 < ε^2 at hy
  rw [dist_comm]
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp hy

theorem Family.strong {f : Z → Lp E 2 μ} (hf : Continuous f) :
    Continuous (fun z => (F z).lift μ (f z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (Family.strong_fixed μ F hc (f z)).tendsto z
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto z) _ (half_pos hε),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with y h₁ h₂
  refine (dist_triangle _ ((F y).lift μ (f z)) _).trans_lt ?_
  rw [((F y).lift μ).isometry.dist_eq]
  exact (add_lt_add h₁ h₂).trans_eq (add_halves ε)

end UV.MassShell
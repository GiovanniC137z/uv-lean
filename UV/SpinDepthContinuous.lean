import UV.SpinDepthInstance

/-! Dependence on a common depth at fixed routing. The derivatives of
the Wilson marks include the dilation of each unit direction. -/
noncomputable section
open Matrix Real MeasureTheory Filter
open scoped Matrix.Norms.L2Operator SchwartzMap Topology

namespace UV.SectorPlane

variable (S : SpinClifford) (v : ℝ) {κ m : ℝ} (hκ : 0<κ) (hm : 0<m)
    (spacing : Fin 3 → ℝ) (hs : ∀ i,0<spacing i)

include hκ in
private theorem spin_direction_continuous {d : ℕ} (u : Fin d → Spatial) (x : Spatial) :
    Continuous (fun r : CTDepth => iteratedFDeriv ℝ d (spinSymbol S v hκ r.2.1) x u) := by
  let F := spinSymbol S v hκ zero_lt_one
  have eq (r : CTDepth) :
      iteratedFDeriv ℝ d (spinSymbol S v hκ r.2.1) x u =
        (sqrt r.val)⁻¹ • ((sqrt r.val)^d • iteratedFDeriv ℝ d F (sqrt r.val • x) u) := by
    let T := sqrt r.val • ContinuousLinearMap.id ℝ Spatial
    let U := (sqrt r.val)⁻¹ • ContinuousLinearMap.id ℝ DiracMatrix
    have hd : ⇑(spinSymbol S v hκ r.2.1)=U ∘ (F ∘ T) := funext (spin_scale S v hκ r.2.1)
    have smooth := F.smooth (n := (d:ℕ∞))
    rw [hd,U.iteratedFDeriv_comp_left (smooth.comp T.contDiff).contDiffAt le_rfl,
      T.iteratedFDeriv_comp_right smooth x le_rfl]
    change (sqrt r.val)⁻¹ • iteratedFDeriv ℝ d F (sqrt r.val • x) (fun i => sqrt r.val • u i) = _
    rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => sqrt r.val) u]
    simp
  simp_rw [eq]
  have hc : Continuous (fun x => iteratedFDeriv ℝ d F x u) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Spatial) DiracMatrix u).continuous.comp
      (F.smooth (n := (d:ℕ∞))).continuous_iteratedFDeriv'
  have ha : Continuous (fun r : CTDepth => sqrt r.val) := continuous_subtype_val.sqrt
  exact (ha.inv₀ (fun r => (sqrt_pos.mpr r.2.1).ne')).smul
    ((ha.pow d).smul (hc.comp (ha.smul continuous_const)))

theorem spin_mark_continuous {d : ℕ} (u : Fin d → UnitVector Spatial) (b : Spatial)
    (q : Fin d → Spatial) (x : Spatial) :
    Continuous (fun r : CTDepth => gradedWilsonMark (spinSymbol S v hκ r.2.1) u b q x) := by
  let μ := twoBandPathFractions d
  let A (s : Fin d → ℝ) := x+(b+∑ j,s j • q j)
  let F (r : CTDepth) s := iteratedFDeriv ℝ d (spinSymbol S v hκ r.2.1) (A s) (fun i => (u i).val)
  have hf (r : CTDepth) : Continuous (F r) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Spatial) DiracMatrix
      (fun i => (u i).val)).continuous.comp
       ((spinSymbol S v hκ r.2.1).smooth (n := (d:ℕ∞))).continuous_iteratedFDeriv').comp
         (by unfold A; fun_prop)
  obtain ⟨C,hC,hbound⟩ := spin_depth_bounds S v hκ zero_lt_one zero_lt_one zero_lt_one d
  apply continuous_iff_continuousAt.mpr
  intro r
  let B := C*(r.val/2)⁻¹^6
  apply continuousAt_of_dominated (F:=F) (μ:=μ) (Eventually.of_forall (fun t => (hf t).aestronglyMeasurable))
    _ (integrable_const B) (ae_of_all _ fun s => (spin_direction_continuous S v hκ _ (A s)).continuousAt)
  have ht : ∀ᶠ t : CTDepth in 𝓝 r, r.val/2<t.val :=
    continuous_subtype_val.continuousAt.eventually (lt_mem_nhds (half_lt_self r.2.1))
  filter_upwards [ht] with t h
  apply ae_of_all
  intro s
  have hle : ‖F t s‖ ≤ ‖iteratedFDeriv ℝ d (spinSymbol S v hκ t.2.1) (A s)‖ := by
    simpa only [F,fun i => (u i).property,Finset.prod_const_one,mul_one] using
      (iteratedFDeriv ℝ d (spinSymbol S v hκ t.2.1) (A s)).le_opNorm (fun i => (u i).val)
  apply hle.trans
  apply ((spinSymbol S v hκ t.2.1).norm_iteratedFDeriv_le_seminorm ℝ d _).trans
  apply (hbound t t.2.1 t.2.2).1.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr t.2.1.le)
    (inv_anti₀ (half_pos r.2.1) h.le) _) hC

theorem spin_inverse_continuous (t : ℝ) (x : RootMomentum) :
    let D := spinDepthModel S v hκ hm spacing hs
    Continuous (fun r => (D.M r).rooted.inverse m t x) := by
  intro D
  let A := fun r => (((D.M r).rooted.data x.2).scale t).symbol m x.1
  have hc : Continuous A := by
    have hv : Continuous (fun r : CTDepth => spinSymbol S v hκ r.2.1 x.2) := by
      simp_rw [spin_symbol_apply]
      fun_prop
    change Continuous (fun r : CTDepth => (Complex.I*(x.1:ℂ)) • (1:DiracMatrix) +
      ((m:ℂ) • S.β + (t:ℂ) • spinSymbol S v hκ r.2.1 x.2))
    exact continuous_const.add (continuous_const.add (hv.const_smul (t:ℂ)))
  apply continuous_iff_continuousAt.mpr
  intro r
  apply (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    ((((D.M r).rooted.data x.2).scale t).symbol_unit hm x.1)))

variable {Q P K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]

private theorem depth_combination_continuous {B : Type*} {G : B → CTField Q (CTDepth → DiracMatrix)}
    {f} (h : CTCombination G f) (s : Q) (x : RootMomentum)
    (hc : ∀ j, Continuous (G j s x)) : Continuous (f s x) := by
  induction h with
  | zero => exact continuous_const
  | atom j => exact hc j
  | add _ _ ha hb => exact ha.add hb
  | scale u _ _ _ _ ih => exact ih.const_smul (u s)

theorem spin_hop_continuous (U : CTRootedSource Q P K) (hU : U.straight)
    (us : List P) (i j : K) (s : Q) (x : RootMomentum) :
    let D := spinDepthModel S v hκ hm spacing hs
    Continuous (fun r => ctJet us ((U.action (D.M r).rooted).hop i j s x) 0) := by
  intro D
  apply depth_combination_continuous (U.hopping_depth D hU us i j) s x
  exact fun w => spin_mark_continuous S v hκ w.direction (w.base s) (fun l => w.photon l s) x.2

theorem spin_operator_continuous (U : CTRootedSource Q P K) (hU : U.straight)
    (a : P) (us : List P) (i j : K) (s : Q) (x : RootMomentum) (t : ℝ) :
    let D := spinDepthModel S v hκ hm spacing hs
    Continuous (fun r => ctJet (a::us) ((U.action (D.M r).rooted).operator m (fun _ => t) i j s x) 0) := by
  intro D
  simp only [CTAction.operator_jet]
  have hw := depth_combination_continuous (U.spatial_depth D hU (a::us) i j) s x
    (fun w => spin_mark_continuous S v hκ w.direction (w.base s) (fun l => w.photon l s) x.2)
  have hv := depth_combination_continuous (U.temporal_depth D (a::us) i j) s x (by
    rintro (_|w)
    · exact continuous_const
    · exact spin_mark_continuous S v hκ w.direction (w.base s) (fun l => w.photon l s) x.2)
  exact hv.add (hw.const_smul (t:ℂ))

end UV.SectorPlane

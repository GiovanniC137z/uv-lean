import UV.ChargedRadialFormGraph
import UV.ChargedRadialCutoff

/-! On the real radial Hilbert space the smooth test form closes to the
square-root graph of the explicit Green spectrum. Thus the Dirichlet
endpoint condition and the singular tip use the Friedrichs form. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology ContDiff
namespace UV.ChargedBridge

private theorem tendsto_of_norm_square {H : Type*} [NormedAddCommGroup H] {f : ℕ → H} {v : H}
    (h : Tendsto (fun n => ‖f n-v‖^2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp h

/-- The squared second-coordinate norm on the tests is their Dirichlet
integral. The product norm therefore induces the ordinary form norm there.
The closure is computed here from the compact tests at both endpoints. -/
theorem friedrichs_form_closure (J : AngularCharge) (b : ChargedBasis J) :
    (Submodule.span ℝ (smoothCorePairs b)).topologicalClosure = spectralFormGraph b := by
  apply core_closure_of_eigenvectors b
  intro i
  let u := b.u i
  let f := b.basis i
  let E := b.energy i
  have hu := b.classicalMode i
  obtain ⟨htest,hL,hQ⟩ := cutoff_mode_limits hu
  let U := fun (n : ℕ) (r : ℝ) => radialCutoff n r*u r
  let F := fun n => regularRadial (U n) (htest n).1.continuous
  choose W hW hnorm using fun n => compact_core_lift b (U n) (htest n).1 (htest n).2
  have hF : Tendsto F atTop (𝓝 f) := by
    apply tendsto_of_norm_square
    apply hL.congr
    intro n
    apply radial_norm (F n-f)
    filter_upwards [Lp.coeFn_sub (F n) f,regularRadial_coe (U n) (htest n).1.continuous,b.represents i] with r hs hr hu
    change (F n-f) r = U n r-u r
    rw [hs,Pi.sub_apply,show F n r = _ from hr,show f r = _ from hu]
  let w := sqrt E • f
  have hE : 0 ≤ E := (by positivity : 0 ≤ 2+((J:ℤ):ℝ)^2).trans hu.energy_floor.le
  have hunit : ‖f‖ = 1 := b.basis.orthonormal.norm_eq_one i
  have hw : ‖w‖^2 = E := by simp [w,norm_smul,hunit,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hE]
  have hin : Tendsto (fun n => ⟪f,F n⟫_ℝ) atTop (𝓝 1) := by
    have T := (continuous_const.inner continuous_id : Continuous (fun y : RealRadialL2 => ⟪f,y⟫_ℝ)).continuousAt.tendsto.comp hF
    simpa only [Function.comp_def,real_inner_self_eq_norm_sq,hunit,one_pow] using T
  have hin' : Tendsto (fun n => ⟪W n,w⟫_ℝ) atTop (𝓝 E) := by
    have T := hin.const_mul E
    simp only [mul_one] at T
    apply T.congr
    intro n
    have H := hW n i
    change ⟪f,W n⟫_ℝ = sqrt E * ⟪f,F n⟫_ℝ at H
    change _ = ⟪W n,sqrt E • f⟫_ℝ
    rw [real_inner_smul_right,real_inner_comm f (W n),H,←mul_assoc,Real.mul_self_sqrt hE]
  have hWn : Tendsto (fun n => ‖W n‖^2) atTop (𝓝 E) := hQ.congr (fun n => (hnorm n).symm)
  have hWlim : Tendsto W atTop (𝓝 w) := by
    apply tendsto_of_norm_square
    have T := (hWn.sub (hin'.const_mul 2)).add_const E
    rw [show E-2*E+E = 0 by ring] at T
    exact T.congr (fun n => by rw [norm_sub_sq_real,hw])
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hF.prodMk_nhds hWlim)
  apply Eventually.of_forall
  intro n
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (show (F n,W n) ∈ smoothCorePairs b from
    ⟨hW n,U n,(htest n).1,(htest n).2,rfl⟩))

end UV.ChargedBridge

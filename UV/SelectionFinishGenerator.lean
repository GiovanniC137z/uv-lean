import UV.SelectionFinishMode

/-! Strong first-order expansion of the neutral Friedrichs heat operator
on Green images. The dense approximation uses injectivity of the explicit
neutral Dirichlet Green kernel. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.ExpandedNeutralRadial
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace
open private heat_smooth heat_norm from UV.NeutralFinishProduct
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat

private theorem dense_lift (f : RealRadialL2) : radialComplexLift f ∈ closure (range G) := by
  have dense := UV.ExpandedRadialOperator.inverse_domain_dense _ neutralGreenOperator_injective neutralGreenOperator_symmetric
  have hf : f ∈ closure (range neutralGreenOperator) := dense f
  refine map_mem_closure radialComplexLift.continuous hf ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨radialComplexLift g,by rw [G,complex_neutral_green_lift,UV.SeamAngular.selection_green_eq]⟩

private theorem approximate (A : ℕ→Op) (c : ∀ n,‖A n‖≤1)
    (lim : Tendsto (fun n => A n*G) atTop (𝓝 G))
    (x : RadialL2) (hx : x ∈ closure (range G)) :
    Tendsto (fun n => A n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  have lv : Tendsto (fun n => A n (G v)) atTop (𝓝 (G v)) :=
    (ContinuousLinearMap.apply ℂ RadialL2 v).continuous.continuousAt.tendsto.comp lim
  filter_upwards [Metric.tendsto_nhds.mp lv (ε/3) (by positivity)] with n hn
  have hc : dist (A n x) (A n (G v)) < ε/3 := by
    rw [dist_eq_norm,←map_sub]
    exact (((A n).le_of_opNorm_le (c n) _).trans (one_mul _).le).trans_lt (dist_eq_norm x (G v) ▸ hv)
  exact (dist_triangle4_right _ _ (A n (G v)) (G v)).trans_lt (by linarith)

private theorem commute (t : ℝ) : Commute G (1-P t) := by
  have c := cfc_commute_cfc (fun x : ℝ => x) (inverseHeat t) G
  rw [cfc_id' ℝ G complex_neutral_green_isPositive.isSelfAdjoint] at c
  exact (Commute.one_right G).sub_right c

private theorem pg : 0≤G := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive

private theorem strong_heat (h : ℕ→ℝ) (hp : ∀ n,0<h n) (hz : Tendsto h atTop (𝓝 0))
    (x : RadialL2) (hx : x ∈ closure (range G)) :
    Tendsto (fun n => P (h n) x) atTop (𝓝 x) := by
  apply approximate (fun n => P (h n)) (fun n => heat_norm (hp n) pg) _ x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hz
  intro n
  change ‖P (h n)*G-G‖ ≤ _
  rw [norm_sub_rev,show G-P (h n)*G=(1-P (h n))*G by rw [sub_mul,one_mul],←(commute _).eq]
  exact (heat_smooth (hp n) pg).1

private theorem strong_diff (h : ℕ→ℝ) (hp : ∀ n,0<h n) (hz : Tendsto h atTop (𝓝 0))
    (x : RadialL2) (hx : x ∈ closure (range G)) :
    Tendsto (fun n => (h n)⁻¹ • (G x-P (h n) (G x))) atTop (𝓝 x) := by
  let A := fun n => (h n)⁻¹ • ((1-P (h n))*G)
  have eq (n) : A n = (h n)⁻¹ • (G*(1-P (h n))) := by unfold A; rw [(commute _).eq]
  have b (n) : ‖A n‖≤1 := by
    rw [eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hp n)).le]
    exact (inv_mul_le_iff₀ (hp n)).mpr (by rw [mul_one]; exact (heat_smooth (hp n) pg).1)
  suffices lim : Tendsto (fun n => A n*G) atTop (𝓝 G) from approximate A b lim x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun n => h n/2) atTop (𝓝 0) := by simpa using hz.div_const 2
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro n
  change ‖A n*G-G‖ ≤ _
  rw [eq,smul_mul_assoc,mul_assoc,←(commute _).eq]
  rw [show (h n)⁻¹ • (G*(G*(1-P (h n))))-G =
    (h n)⁻¹ • (G*(G*(1-P (h n)))-h n • G) by rw [smul_sub, inv_smul_smul₀ (hp n).ne']]
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le,inv_mul_le_iff₀ (hp n),
    show h n*(h n/2)=h n^2/2 by ring]
  exact (heat_smooth (hp n) pg).2

/-- The neutral heat derivative and continuity needed for splitting on
a charged eigenvector, without a lower spectral cutoff. -/
theorem selection_generator_limit (h : ℕ→ℝ) (hp : ∀ n,0<h n) (hz : Tendsto h atTop (𝓝 0))
    (f : RealRadialL2) (E : ℝ) :
    let z := radialComplexLift f
    let x := complexNeutralGreen z
    Tendsto (fun n => (h n)⁻¹ • (x-neutralFriedrichsHeat (h n) x)) atTop (𝓝 z) ∧
    Tendsto (fun n => neutralFriedrichsHeat (h n) (z-E • x)) atTop (𝓝 (z-E • x)) := by
  intro z x
  have h1 := strong_heat h hp hz z (dense_lift f)
  have h2 := strong_heat h hp hz x (subset_closure ⟨z,rfl⟩)
  refine ⟨strong_diff h hp hz z (dense_lift f),?_⟩
  apply (h1.sub (tendsto_const_nhds (x:=E) |>.smul h2)).congr
  intro n
  rw [map_sub]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]

end UV.OpticalPairVolume

import UV.ChargedSobolevEvaluation

/-! Give the heat flow a continuous forcing, apply the point evaluation
estimate, then test on the half-time heat column. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel

variable {ι : Type*}

theorem heat_forcing (d : RadialHeatData ι) {t : ℝ} (ht : 0<t) (h : RealRadialL2) :
    ∃ f : ℝ → ℝ, ∃ hf : Continuous f,
      let v := regularRadial f hf
      d.green v = d.heat t h ∧ t*‖v‖ ≤ ‖h‖ ∧ ‖d.heat t h‖ ≤ ‖h‖ := by
  let E := fun i => (d.eigenvalue i)⁻¹
  have hE : ∀ i, 0 ≤ E i := fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le
  let P := fun n => powerHeat d.basis E hE n ht h
  let f := fun x => ⟪d.row x, P 2⟫
  have hf : Continuous f :=
    (kernelRow_continuous d.kernel d.bound d.measurable d.bounded d.continuous_left).inner
      continuous_const
  have hP : d.green (P 2) = P 1 := by
    apply d.basis.repr.injective
    apply lp.ext
    funext i
    unfold P E
    rw [green_basis_coeff d.basis d.eigenvalue d.green d.green_symmetric d.eigenvector,
      powerHeat_repr,powerHeat_repr]
    field_simp [(d.eigenvalue_pos i).ne']
  have he : regularRadial f hf = P 1 := by
    rw [←hP]
    apply Lp.ext
    filter_upwards [regularRadial_coe f hf,kernelOperator_coe d.kernel d.bound d.measurable
      d.bounded (P 2)] with x hx hy
    exact hx.trans ((kernelRow_pair d.kernel d.bound d.measurable d.bounded x _).trans hy.symm)
  refine ⟨f,hf,?_⟩
  dsimp only
  rw [he]
  refine ⟨green_powerHeat_one d.basis d.eigenvalue d.eigenvalue_pos d.green d.green_symmetric
    d.eigenvector ht h,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left (powerHeat_bound d.basis E hE 1 ht h) ht.le).trans_eq
    norm_num
    field_simp
  · have h0 := powerHeat_bound d.basis E hE 0 ht h
    simpa only [powerHeat_zero,Nat.factorial_zero,Nat.cast_one,pow_zero,div_one,one_mul] using h0


theorem smoothing {J : AngularCharge} (b : ChargedBasis J) {t r : ℝ}
    (ht : 0<t) (hr : r∈Ioc 0 1) (h : RealRadialL2) :
    √t*⟪heatColumn (data b) ht r,h⟫^2 ≤ 2*‖h‖^2 := by
  let d := data b
  obtain ⟨f,hf,he,hv,hu⟩ := heat_forcing d ht h
  let v := regularRadial f hf
  let hc := angularScale_pos J
  have hd : d.green = greenOperator hc := kernelOperator_charged hc
  have hG : greenOperator hc v = d.heat t h := hd.symm ▸ he
  have hp : ⟪heatColumn d ht r,h⟫ = greenResponse (angularScale J) v r := by
    have h1 : (fun x => ⟪heatColumn d ht x,h⟫) =ᵐ[radialMeasure]
        greenResponse (angularScale J) v := by
      have h0 := greenOperator_coe hc v
      rw [hG] at h0
      filter_upwards [d.heatKernel_realization ht h,h0] with x hs hx
      rw [realization]
      exact hs.symm.trans hx
    exact Measure.eqOn_Ioc_of_ae_eq volume h1
      ((heatColumn_continuous d ht).inner continuous_const).continuousOn
      (greenResponse_continuous hc v).continuousOn hr
  change √t * ⟪heatColumn d ht r,h⟫ ^ 2 ≤ _
  rw [hp]
  apply (point_evaluation hc ht hr f hf).trans
  change ‖greenOperator hc v‖^2 + t*⟪v,greenOperator hc v⟫ ≤ _
  rw [hG]
  have hc' := (le_abs_self _).trans (abs_real_inner_le_norm v (d.heat t h))
  have hx : t*⟪v,d.heat t h⟫ ≤ ‖h‖*‖h‖ := (mul_le_mul_of_nonneg_left hc' ht.le).trans (by
    rw [←mul_assoc]
    exact mul_le_mul hv hu (norm_nonneg _) (norm_nonneg _))
  nlinarith only [hx,pow_le_pow_left₀ (norm_nonneg _) hu 2]

theorem smoothing_diagonal {J : AngularCharge} (b : ChargedBasis J) {t r : ℝ}
    (ht : 0<t) (hr : r∈Ioc 0 1) : (data b).heatKernel t r r ≤ 4/√t := by
  let v := heatColumn (data b) (half_pos ht) r
  have hv : √(t/2)*⟪v,v⟫^2 ≤ 2*‖v‖^2 := smoothing b (half_pos ht) hr v
  rw [gram _ ht]
  change ⟪v,v⟫ ≤ _
  rw [real_inner_self_eq_norm_sq] at hv ⊢
  rw [le_div_iff₀ (sqrt_pos.mpr ht)]
  have hroot : √t ≤ 2*√(t/2) := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,sq_sqrt ht.le,sq_sqrt (half_pos ht).le]; linarith
  rcases (sq_nonneg ‖v‖).eq_or_lt with hv0|hv0
  · rw [←hv0,zero_mul]; norm_num
  apply le_of_mul_le_mul_right _ hv0
  nlinarith only [hv,mul_le_mul_of_nonneg_right hroot (sq_nonneg (‖v‖^2))]

end UV.ChargedSurvival

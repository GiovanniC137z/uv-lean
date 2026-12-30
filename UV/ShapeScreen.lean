import UV.ShapeBoxes
import UV.CarrierPlacement

/-! Resolve the transverse screen in four dimensions. Isotropic averaging follows by reflection and the trace, for every real unit polarization. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



open UV.CarrierResponse

theorem screen (p v : V) :
    ‖transverse p v‖^2 = ‖v‖^2 - ⟪p,v⟫^2/‖p‖^2 := by
  by_cases hp : p=0
  · simp [hp,transverse]
  rw [transverse,norm_sub_sq_real,norm_smul,real_inner_smul_right,real_inner_comm p v,
    Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp [norm_ne_zero_iff.mpr hp]
  ring

theorem screen_bound (p : V) {v : V} (hv : ‖v‖=1) :
    ‖transverse p v‖^2 ≤ 1 := by
  rw [screen,hv,one_pow]
  exact sub_le_self _ (by positivity)

theorem screen_trace (e : OrthonormalBasis (Fin 4) ℝ V) {p : V} (hp : p≠0) :
    ∑ i, ‖transverse p (e i)‖^2 = 3 := by
  simp only [screen,e.orthonormal.norm_eq_one,one_pow,Finset.sum_sub_distrib,←Finset.sum_div]
  have hs : ∑ i, ⟪p,e i⟫^2 = ‖p‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←e.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm p (e i),sq]
  rw [hs,div_self (by have := norm_ne_zero_iff.mpr hp; positivity)]
  norm_num

theorem screen_invariant (W : V → ℝ) (hW : ∀ x y : V, ‖x‖=‖y‖ → W x=W y)
    {u v : V} (h : ‖u‖=‖v‖) :
    (∫ p,W p*‖transverse p u‖^2) = ∫ p,W p*‖transverse p v‖^2 := by
  let e := (ℝ ∙ (u-v))ᗮ.reflection
  have he : e u=v := Submodule.reflection_sub h
  rw [←e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun p => W p*‖transverse p v‖^2)]
  apply integral_congr_ae
  filter_upwards with p
  rw [hW (e p) p (e.norm_map p),screen,screen,←he,e.norm_map,e.norm_map,e.inner_map_map]

theorem isotropic_screen (W : V → ℝ) (hi : Integrable W) (hW : ∀ x y : V, ‖x‖=‖y‖ → W x=W y)
    {v : V} (hv : ‖v‖=1) :
    (∫ p,W p*‖transverse p v‖^2) = 3/4 * ∫ p,W p := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have h (i : Fin 4) : Integrable (fun p => W p * ‖transverse p (e i)‖^2) := by
    refine hi.norm.mono' (hi.aestronglyMeasurable.mul ?_) ?_
    · apply Measurable.aestronglyMeasurable
      unfold transverse
      fun_prop
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (screen_bound p (e.orthonormal.norm_eq_one i))
  have hn : ∑ i, (∫ p,W p*‖transverse p (e i)‖^2) = (∫ p,W p)*3 := by
    rw [←integral_finset_sum _ (fun i _ => h i),←integral_mul_const]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x : V ∂volume, x≠0 by simp [ae_iff]] with p hp
    rw [←Finset.mul_sum,screen_trace e hp]
  have hconst (i : Fin 4) := screen_invariant W hW ((e.orthonormal.norm_eq_one i).trans hv.symm)
  simp_rw [hconst,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  norm_num at hn
  linarith only [hn]

end UV.FixedShape

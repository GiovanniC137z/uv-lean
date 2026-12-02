import UV.OrthogonalTensorClassification

/-! The full transverse tensor form, derived from O(4) covariance and the
Ward identity.  Its scalar is a function of squared momentum.  A separate
limit argument proves that any continuous Ward tensor vanishes at zero;
no regularity of the scalar is assumed for that implication. -/

noncomputable section
open Filter
open scoped RealInnerProductSpace Topology

namespace UV

def transverseScalarCoefficient (P : MomentumFour → EuclideanBilinearTensor) (s : ℝ) : ℂ :=
  P (Real.sqrt s • euclideanAxis 0) (euclideanAxis 1) (euclideanAxis 1) / (s : ℂ)

theorem reflection_to_axis (q : MomentumFour) :
    (ℝ ∙ (q - ‖q‖ • euclideanAxis 0))ᗮ.reflection q = ‖q‖ • euclideanAxis 0 := by
  apply Submodule.reflection_sub
  rw [norm_smul, euclidean_axis_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]

theorem orthogonally_covariant_transverse_tensor
    (P : MomentumFour → EuclideanBilinearTensor) (hP : OrthogonallyCovariantTensor P)
    (hWard : ∀ q, q ≠ 0 → ∀ y, P q q y = 0)
    (q : MomentumFour) (hq : q ≠ 0) (x y : MomentumFour) :
    P q x y =
      (((‖q‖ ^ 2 * inner ℝ x y - inner ℝ q x * inner ℝ q y) : ℝ) : ℂ) *
        transverseScalarCoefficient P (‖q‖ ^ 2) := by
  let U := (ℝ ∙ (q - ‖q‖ • euclideanAxis 0))ᗮ.reflection
  have hU : U q = ‖q‖ • euclideanAxis 0 := reflection_to_axis q
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hx : inner ℝ q x = ‖q‖ * (U x) 0 := by
    rw [← U.inner_map_map q x, hU, inner_smul_left, euclidean_axis_coordinate]
    simp
  have hy : inner ℝ q y = ‖q‖ * (U y) 0 := by
    rw [← U.inner_map_map q y, hU, inner_smul_left, euclidean_axis_coordinate]
    simp
  have hshape : inner ℝ x y - (U x) 0 * (U y) 0 =
      (‖q‖ ^ 2 * inner ℝ x y - inner ℝ q x * inner ℝ q y) / ‖q‖ ^ 2 := by
    rw [hx, hy]
    field_simp
  calc
    P q x y = P (‖q‖ • euclideanAxis 0) (U x) (U y) := by rw [← hU]; exact (hP U q x y).symm
    _ = ((inner ℝ x y - (U x) 0 * (U y) 0 : ℝ) : ℂ) *
        P (‖q‖ • euclideanAxis 0) (euclideanAxis 1) (euclideanAxis 1) := by
      rw [covariant_axis_tensor_classification P hP hWard hn, U.inner_map_map]
    _ = _ := by
      rw [hshape, transverseScalarCoefficient, Real.sqrt_sq (norm_nonneg q), Complex.ofReal_div]
      ring

theorem orthogonally_covariant_transverse_components
    (P : MomentumFour → EuclideanBilinearTensor) (hP : OrthogonallyCovariantTensor P)
    (hWard : ∀ q, q ≠ 0 → ∀ y, P q q y = 0)
    (q : MomentumFour) (hq : q ≠ 0) (i j : Fin 4) :
    P q (euclideanAxis i) (euclideanAxis j) =
      (((‖q‖ ^ 2 * (if i = j then 1 else 0) - q i * q j) : ℝ) : ℂ) *
        transverseScalarCoefficient P (‖q‖ ^ 2) := by
  rw [orthogonally_covariant_transverse_tensor P hP hWard q hq,
    euclidean_axis_inner, real_inner_comm (euclideanAxis i) q,
    real_inner_comm (euclideanAxis j) q, euclidean_axis_coordinate, euclidean_axis_coordinate]

theorem continuous_ward_tensor_zero
    (P : MomentumFour → EuclideanBilinearTensor)
    (hWard : ∀ q, q ≠ 0 → ∀ y, P q q y = 0)
    (hcont : ∀ x y, ContinuousAt (fun q => P q x y) 0) : P 0 = 0 := by
  ext x y
  by_cases hx : x = 0
  · simp [hx]
  · have hc : ContinuousAt (fun t : ℝ => P (t • x) x y) 0 := by
      have hc0 : ContinuousAt (fun q => P q x y) ((0 : ℝ) • x) := by simpa using hcont x y
      have hs : ContinuousAt (fun t : ℝ => t • x) 0 := by fun_prop
      exact hc0.comp (f := fun t : ℝ => t • x) hs
    have hzero : (fun t : ℝ => P (t • x) x y) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have hw := hWard (t • x) (smul_ne_zero ht0 hx) y
      rw [map_smul, LinearMap.smul_apply, Complex.real_smul] at hw
      exact (mul_eq_zero.mp hw).resolve_left (Complex.ofReal_ne_zero.mpr ht0)
    have hlim : Tendsto (fun t : ℝ => P (t • x) x y) (𝓝[≠] 0) (𝓝 (P 0 x y)) := by
      simpa only [zero_smul] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hzlim : Tendsto (fun t : ℝ => P (t • x) x y) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' hzero.symm
    simpa using tendsto_nhds_unique hlim hzlim

end UV

import UV.ZeroMixedTrace

/-! The three transverse components of the Hessian on an axial ray.
Reflections kill mixed terms. Signed permutations preserve the actual
reciprocal grid, so all three diagonal entries agree at each volume. -/

noncomputable section
open UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open UV.FurtherCurvatureShell
open scoped RealInnerProductSpace
namespace UV.MarkedRay

set_option maxHeartbeats 1400000

def flipAxis (i : Fin 4) : Motion := (ℝ ∙ (osAxis i).val)ᗮ.reflection

theorem flip_coordinate (i j : Fin 4) (x : OSFourSpace) :
    flipAxis i x j = if i = j then -(x j) else x j := by
  rw [flipAxis, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    (osAxis i).property, RCLike.ofReal_one, one_pow, div_one, two_smul]
  by_cases h : i = j
  · subst j
    simp [osAxis, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
  · simp [osAxis, h, Ne.symm h, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]

theorem flip_other {i j : Fin 4} (h : i ≠ j) :
    flipAxis i (osAxis j).val = (osAxis j).val := by
  apply Submodule.reflection_mem_subspace_eq_self
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  simp [osAxis, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, h]

def flipMode (i : Fin 4) : TorusMode ≃ TorusMode :=
  let f := fun (k : TorusMode) j => if i = j then -(k j) else k j
  have h : Function.Involutive f := by
    intro k
    funext j
    by_cases e : i = j <;> simp [f,e]
  ⟨f,f,h,h⟩

theorem flip_grid (i : Fin 4) (d : ℝ) (k : TorusMode) :
    boxMomentum d (flipMode i k) = flipAxis i (boxMomentum d k) := by
  ext j
  rw [flip_coordinate]
  by_cases h : i = j <;> simp [flipMode, boxMomentum, ChargedDirichlet.modeVector, h]

def swapAxis (i j : Fin 4) : Motion :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

theorem swap_coordinate (i j a : Fin 4) :
    swapAxis i j (osAxis a).val = (osAxis (Equiv.swap i j a)).val := by
  ext b
  rw [swapAxis, LinearIsometryEquiv.piLpCongrLeft_apply]
  change (osAxis a).val ((Equiv.swap i j).symm b) = _
  simp only [osAxis, EuclideanSpace.single_apply, Equiv.symm_apply_eq]

def swapMode (i j : Fin 4) : TorusMode ≃ TorusMode :=
  let f := fun (k : TorusMode) a => k (Equiv.swap i j a)
  have h : Function.Involutive f := by
    intro k
    funext a
    simp [f]
  ⟨f,f,h,h⟩

theorem swap_grid (i j : Fin 4) (d : ℝ) (k : TorusMode) :
    boxMomentum d (swapMode i j k) = swapAxis i j (boxMomentum d k) := by
  ext b
  rw [swapAxis, LinearIsometryEquiv.piLpCongrLeft_apply]
  change _ = boxMomentum d k ((Equiv.swap i j).symm b)
  simp [swapMode, boxMomentum, ChargedDirichlet.modeVector]

theorem locked_axis {u : ConeUnitDirection} {i : Fin 4}
    (h : ∀ x, heatSectorCoordinates x i = ⟪x, u.val⟫) :
    lockedUnit u = osAxis i := by
  apply Subtype.ext
  change heatSectorCoordinates u.val = (osAxis i).val
  have hinner : ⟪heatSectorCoordinates u.val, (osAxis i).val⟫ = 1 := by
    rw [osAxis, EuclideanSpace.inner_single_right, h, real_inner_self_eq_norm_sq, u.property, one_pow]
    simp
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hsq : ‖heatSectorCoordinates u.val - (osAxis i).val‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hinner, heatSectorCoordinates.norm_map, u.property, (osAxis i).property]
    norm_num
  exact sq_eq_zero_iff.mp hsq

theorem locked_ray (t : ℝ) :
    heatSectorCoordinates (softRayMomentum t) = t • (osAxis 1).val := by
  have h : heatSectorCoordinates softLongitudinal.val = (osAxis 1).val :=
    congrArg Subtype.val (locked_axis heatSectorCoordinates_longitudinal)
  rw [softRayMomentum, map_smul, h]

theorem transverse_scalar {m : ℝ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (d r z t : ℝ) {i j : Fin 4} (hi : i ≠ 1) :
    let q := heatSectorCoordinates (softRayMomentum t)
    mixedBox d r m σ z (osAxis i) (osAxis j) q =
      if i = j then z ^ 2 * boxPolarization d r m σ 1 softTransverse q else 0 := by
  intro q
  by_cases h : i = j
  · subst j
    let L := swapAxis i 2
    have ha : (osAxis 2).val = (1 : ℝ) • L (osAxis i).val := by
      simp only [L, one_smul, swap_coordinate, Equiv.swap_apply_left]
    have hq : L q = q := by
      simp only [q, locked_ray, map_smul, L, swap_coordinate,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (by decide : (1 : Fin 4) ≠ 2)]
    have he := grid_action hm ha ha d r σ z hq (swapMode i 2) (swap_grid i 2 d)
    rw [one_mul, one_mul, ← locked_axis heatSectorCoordinates_transverse, mixed_diagonal hσ] at he
    rw [if_pos rfl]
    exact he.symm
  · have hx : (osAxis i).val = (-1 : ℝ) • flipAxis i (osAxis i).val := by
      rw [flipAxis,Submodule.reflection_orthogonalComplement_singleton_eq_neg,neg_one_smul,neg_neg]
    have hy : (osAxis j).val = (1 : ℝ) • flipAxis i (osAxis j).val := by
      rw [one_smul, flip_other h]
    have hq : flipAxis i q = q := by rw [show q = _ from locked_ray t, map_smul, flip_other hi]
    have he := grid_action hm hx hy d r σ z hq (flipMode i) (flip_grid i d)
    rw [if_neg h]
    linarith

end UV.MarkedRay

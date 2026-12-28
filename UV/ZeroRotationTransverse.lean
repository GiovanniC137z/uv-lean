import UV.ZeroRotationFrame

/-! Identify the three-by-three transverse block on the soft ray. The carrier coordinate is used only to evaluate the common continuum scalar. The result applies to any direction in the Euclidean sector plane. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V] (G : HeatSewing h t V (Fin 2))
variable {m a : ℝ} (hm : 0<m) (ha : 0<a) (e : ℝ)
  {T : Fin t → Chord h →L[ℝ] K} (hT : Isotropic T)

def toward (v : UnitVector K) : Motion := (ℝ ∙ ((osAxis 0).val-v.val))ᗮ.reflection

theorem toward_unit (v : UnitVector K) : frameUnit (toward v) 0 = v := by
  apply Subtype.ext
  exact Submodule.reflection_sub ((osAxis 0).property.trans v.property.symm)

theorem frame_inner (B : Motion) (i j : Fin 4) :
    ⟪(frameUnit B i).val,(frameUnit B j).val⟫ = if i=j then 1 else 0 := by
  simp only [frameUnit,B.inner_map_map]
  by_cases hi : i=j
  · subst j
    rw [real_inner_self_eq_norm_sq,(osAxis i).property,one_pow,if_pos rfl]
  · simp [osAxis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,hi]

theorem transverse_projection (B : Motion) (i j : Fin 4) (hj : j≠0) :
    wilsonTransverseEntry (frameUnit B i) (frameUnit B j) (frameUnit B 0).val =
      if i=j then 1 else 0 := by
  have h : (frameUnit B j).val ∈ (ℝ ∙ (frameUnit B 0).val)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((frame_inner B 0 j).trans (if_neg hj.symm))
  rw [wilsonTransverseEntry,Submodule.starProjection_eq_self_iff.mpr h,frame_inner]

include hm ha hT

theorem basic_tensor (i j : Fin 4) (hi : i ≠ 0) (x : ℝ) :
    tensor G a m e basic i j (x • (osAxis 0).val) T 0 =
      if i=j then tensor G a m e basic 1 1 (x • (osAxis 0).val) T 0 else 0 := by
  by_cases h : i=j
  · subst j
    have hq : swapAxis 1 i (x • (osAxis 0).val) = x • (osAxis 0).val := by
      rw [map_smul,swap_coordinate,Equiv.swap_apply_of_ne_of_ne
        (by decide : (0:Fin 4)≠1) hi.symm]
    have hh := tensor_change G hm ha e hT basic (swapAxis 1 i) (Equiv.swap 1 i)
      (fun _ => 1) (fun _ => by norm_num)
      (fun k => by rw [one_smul,swap_coordinate];rfl) 1 1 (x • (osAxis 0).val)
    simpa only [hq,Equiv.swap_apply_left,Complex.ofReal_one,one_mul,if_pos rfl] using hh
  · rw [if_neg h]
    let s := fun k : Fin 4 => if i=k then (-1:ℝ) else 1
    have hf (k) : (frameUnit basic k).val = s k • flipAxis i (osAxis k).val := by
      by_cases hk : i=k
      · subst k
        rw [flipAxis,Submodule.reflection_orthogonalComplement_singleton_eq_neg]
        simp only [s,if_pos rfl,neg_one_smul,neg_neg]
        rfl
      rw [flip_other hk,show s k=1 from if_neg hk,one_smul]
      rfl
    have hh := tensor_change G hm ha e hT basic (flipAxis i) (Equiv.refl _) s
      (fun k => by unfold s; split <;> norm_num) hf i j (x • (osAxis 0).val)
    rw [map_smul,flip_other hi,show s i= -1 from if_pos rfl,show s j=1 from if_neg h,
      Complex.ofReal_neg,Complex.ofReal_one,mul_one,neg_one_mul] at hh
    simp only [Equiv.refl_apply] at hh
    linear_combination (1/2:ℂ)*hh

theorem transverse_tensor (B : Motion) (i j : Fin 4) (hi : i≠0) (hj : j≠0) (x : ℝ) :
    tensor G a m e B i j (x • (frameUnit B 0).val) T 0 =
      (wilsonTransverseEntry (frameUnit B i) (frameUnit B j) (frameUnit B 0).val:ℂ) *
        tensor G a m e basic 1 1 (x • (osAxis 0).val) T 0 := by
  have h := tensor_change G hm ha e hT B B (Equiv.refl _) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by rw [one_smul];rfl) i j (x • (osAxis 0).val)
  rw [map_smul,basic_tensor G hm ha e hT i j hi] at h
  rw [transverse_projection _ _ _ hj]
  by_cases he : i=j <;> simpa [frameUnit,he] using h

end UV.HeatRotation
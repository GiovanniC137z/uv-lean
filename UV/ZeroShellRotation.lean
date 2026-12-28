import UV.ZeroShellFrame

/-! The induced little-group action in rest coordinates. The cocycle follows by cancelling the two intermediate frames, with the relabelled velocity carried along at every step. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

def restEmbed (k : Spatial) : W := (0,k)

def restMap (A : Lorentz) (v : Vel) (x : W) :=
  frame (A.act v) (A.L (frame v x))

theorem rest_origin (A : Lorentz) (v : Vel) : restMap A v origin = origin := by
  rw [restMap,frame_origin]
  change frame (A.act v) (A.act v).val=origin
  conv_lhs => arg 2; rw [←frame_origin (A.act v)]
  rw [frame_twice]

theorem rest_pair (A : Lorentz) (v : Vel) (x y : W) :
    form (restMap A v x) (restMap A v y) = form x y := by
  rw [restMap,restMap,frame_pair,A.pair,frame_pair]

theorem rest_zero (A : Lorentz) (v : Vel) (k : Spatial) : (restMap A v (restEmbed k)).1 = 0 := by
  have h := rest_pair A v (restEmbed k) origin
  rw [rest_origin,origin_form,origin_form] at h
  exact h

def roll (A : Lorentz) (v : Vel) (k : Spatial) := (restMap A v (restEmbed k)).2

theorem roll_eq (A : Lorentz) (v : Vel) (k : Spatial) :
    restEmbed (roll A v k) = restMap A v (restEmbed k) :=
  Prod.ext (rest_zero A v k).symm rfl

theorem roll_after (A B : Lorentz) (v : Vel) (k : Spatial) :
    roll A (B.act v) (roll B v k) = roll (A.after B) v k := by
  change (restMap A (B.act v) (restEmbed (roll B v k))).2 = _
  rw [roll_eq,restMap,restMap,frame_twice]
  rfl

theorem roll_standard (v : Vel) (k : Spatial) : roll standard v k=k := by
  change (frame v (frame v (restEmbed k))).2=k
  rw [frame_twice]
  rfl

theorem roll_undo (A : Lorentz) (v : Vel) (k : Spatial) :
    roll A.back (A.act v) (roll A v k) = k := by
  rw [roll_after]
  change (frame (A.back.act (A.act v)) (A.L.symm (A.L (frame v (restEmbed k))))).2 = k
  rw [A.undo,A.L.symm_apply_apply,frame_twice]
  rfl

theorem roll_redo (A : Lorentz) (v : Vel) (k : Spatial) :
    roll A v (roll A.back (A.act v) k) = k := by
  have h := roll_undo A.back (A.act v) k
  rw [A.undo] at h
  exact h

theorem roll_inner (A : Lorentz) (v : Vel) (x y : Spatial) :
    ⟪roll A v x,roll A v y⟫ = ⟪x,y⟫ := by
  have h := rest_pair A v (restEmbed x) (restEmbed y)
  rw [←roll_eq,←roll_eq] at h
  simpa [form,restEmbed] using h

def rotation (A : Lorentz) (v : Vel) : Spatial ≃ₗᵢ[ℝ] Spatial where
  toFun := roll A v
  invFun := roll A.back (A.act v)
  left_inv := roll_undo A v
  right_inv := roll_redo A v
  map_add' := by
    intro x y
    have he : restEmbed (x+y) = restEmbed x + restEmbed y := by simp [restEmbed]
    simp only [roll,restMap,he,frame_add,map_add,Prod.snd_add]
  map_smul' := by
    intro a x
    have he : restEmbed (a • x) = a • restEmbed x := by simp [restEmbed]
    simp only [roll,restMap,he,frame_smul,map_smul,Prod.smul_snd,RingHom.id_apply]
  norm_map' := by
    intro x
    have h := roll_inner A v x x
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem roll_cont (A : Lorentz) : Continuous (fun x : Vel × Spatial => roll A x.1 x.2) := by
  have hi : Continuous (fun x : Vel × Spatial => restEmbed x.2) :=
    continuous_const.prodMk continuous_snd
  exact (frame_cont.comp ((A.act_cont.comp continuous_fst).prodMk
    (A.L.continuous.comp (frame_cont.comp (continuous_fst.prodMk hi))))).snd

end UV.MassShell
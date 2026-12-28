import UV.ContinuationSectorPlane
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Four-velocities on one sector plane. The first coordinate is the centered carrier coordinate along its assigned unit. The proper time-oriented Lorentz action uses the pulled-back form on that plane. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

abbrev W := ℝ × Spatial

def form (x y : W) : ℝ := x.1*y.1-⟪x.2,y.2⟫

def Future (x : W) := 0<x.1 ∧ 0 < form x x

def shell := {v : W | 0<v.1 ∧ form v v=1}

abbrev Vel := ↥shell

theorem chart_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Plane E) (x y : W) : form (x-y) (x-y) =
      ‖(P.embedGTL x.1 x.2).1-(P.embedGTL y.1 y.2).1‖^2 -
      ‖(P.embedGTL x.1 x.2).2-(P.embedGTL y.1 y.2).2‖^2 := by
  rw [P.pullback_quadratic_form,form,real_inner_self_eq_norm_sq,←sq]
  rfl

theorem form_cont : Continuous (fun p : W × W => form p.1 p.2) := by
  unfold form
  fun_prop

theorem shell_closed : IsClosed shell := by
  have he : shell = {v : W | 1 ≤ v.1 ∧ form v v=1} := by
    ext v
    change 0<v.1 ∧ form v v=1 ↔ 1≤v.1 ∧ form v v=1
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨lt_of_lt_of_le zero_lt_one h.1,h.2⟩⟩
    obtain ⟨h,h'⟩ := h
    rw [form,real_inner_self_eq_norm_sq] at h'
    nlinarith [sq_nonneg ‖v.2‖]
  rw [he]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq (form_cont.comp (continuous_id.prodMk continuous_id)) continuous_const)

def rest : Vel := ⟨(1,0),by simp [shell,form]⟩

theorem future (v : Vel) : Future v.val :=
  ⟨v.property.1,v.property.2.symm ▸ zero_lt_one⟩

structure Lorentz where
  L : W ≃L[ℝ] W
  pair : ∀ x y,form (L x) (L y) = form x y
  time : ∀ x,Future (L x) ↔ Future x
  haar : MeasurePreserving L

instance coordinate_haar : (volume : Measure W).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Spatial)).IsAddHaarMeasure)

theorem unit_det_haar (L : W ≃L[ℝ] W)
    (h : |LinearMap.det (L : W →ₗ[ℝ] W)| = 1) : MeasurePreserving L := by
  have hn : LinearMap.det (L : W →ₗ[ℝ] W) ≠ 0 := (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  refine ⟨L.continuous.measurable,?_⟩
  change Measure.map (L : W →ₗ[ℝ] W) volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,
    abs_inv,h,inv_one,ENNReal.ofReal_one,one_smul]

def Lorentz.back (A : Lorentz) : Lorentz where
  L := A.L.symm
  pair x y := by simpa using (A.pair (A.L.symm x) (A.L.symm y)).symm
  time x := by simpa using (A.time (A.L.symm x)).symm
  haar := MeasurePreserving.symm A.L.toHomeomorph.toMeasurableEquiv A.haar

def Lorentz.after (A B : Lorentz) : Lorentz where
  L := B.L.trans A.L
  pair x y := (A.pair _ _).trans (B.pair x y)
  time x := (A.time _).trans (B.time x)
  haar := A.haar.comp B.haar

def standard : Lorentz where
  L := ContinuousLinearEquiv.refl ℝ W
  pair _ _ := rfl
  time _ := Iff.rfl
  haar := MeasurePreserving.id _

def Lorentz.act (A : Lorentz) (v : Vel) : Vel :=
  ⟨A.L v.val,((A.time _).mpr (future v)).1,(A.pair _ _).trans v.property.2⟩

theorem Lorentz.act_cont (A : Lorentz) : Continuous A.act :=
  (A.L.continuous.comp continuous_subtype_val).subtype_mk _

theorem Lorentz.undo (A : Lorentz) (v : Vel) : A.back.act (A.act v) = v :=
  Subtype.ext (A.L.symm_apply_apply _)

theorem Lorentz.redo (A : Lorentz) (v : Vel) : A.act (A.back.act v) = v :=
  Subtype.ext (A.L.apply_symm_apply _)

end UV.MassShell
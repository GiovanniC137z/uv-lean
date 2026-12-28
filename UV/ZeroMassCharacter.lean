import UV.ZeroMassPhase
import Mathlib.MeasureTheory.Function.L2Space

/-! Recover the strongly continuous translation character by extension from the actual dense range. The additive law holds on the Hilbert completion and commutes with every rotation preserving the graph. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {gap : ℝ} (D : Massive E gap)

theorem Massive.base_dense : DenseRange D.base := D.dense (le_refl (0:ℝ))

theorem Massive.character_exists (t : ℝ) :
    ∃ L : E →L[ℂ] E, (∀ x,L (D.base x) = D.folded t x) ∧ ∀ x,‖L x‖ ≤ ‖x‖ :=
  lift_exists D.base_dense (fun x => (D.folded_norm t x).le)

def Massive.U (t : ℝ) := (D.character_exists t).choose

theorem Massive.core_action (t : ℝ) (x : E) : D.U t (D.base x) = D.folded t x :=
  (D.character_exists t).choose_spec.1 x

theorem Massive.isometry (t : ℝ) (x : E) : ‖D.U t x‖=‖x‖ := by
  refine D.base_dense.induction_on (p:=fun x => ‖D.U t x‖ = ‖x‖) x
    (isClosed_eq (D.U t).continuous.norm continuous_norm) ?_
  intro y
  rw [D.core_action,D.folded_norm]

theorem Massive.clm_law {L R : E →L[ℂ] E}
    (h : ∀ x,L (D.base x) = R (D.base x)) : L=R := by
  ext x
  exact D.base_dense.induction_on (p:=fun x => L x=R x) x
    (isClosed_eq L.continuous R.continuous) h

theorem Massive.commute (t : ℝ) {A : E →L[ℂ] E} (h : Commute D.base A) :
    Commute (D.U t) A := by
  apply show D.U t*A=A*D.U t → Commute (D.U t) A from id
  apply D.clm_law
  intro x
  change D.U t (A (D.base x)) = A (D.U t (D.base x))
  rw [show A (D.base x) = D.base (A x) from DFunLike.congr_fun h.eq.symm x,
    D.core_action,D.core_action]
  exact DFunLike.congr_fun (D.base_star.commute_cfc h (damp t)).eq x

theorem Massive.unit (x : E) : D.U 0 x = x := by
  have h : D.U 0 = 1 := by
    apply D.clm_law
    intro y
    have hz : damp 0 = (fun z : ℂ => z) := by funext z; simp [damp,charM]
    rw [D.core_action,folded,hz,cfc_id' ℂ _ D.base_star.isStarNormal,ContinuousLinearMap.one_apply]
  rw [h,ContinuousLinearMap.one_apply]

theorem Massive.product (a b : ℝ) :
    D.folded a * D.folded b = D.folded (a+b)*D.base := by
  have he : cfc (fun z : ℂ => z) D.base = D.base := cfc_id' ℂ _ D.base_star.isStarNormal
  unfold folded
  rw [←cfc_mul _ _ _ (damp_each _).continuousOn (damp_each _).continuousOn]
  simp_rw [damp_add]
  rw [cfc_mul (damp (a+b)) (fun x => x) _ (damp_each _).continuousOn continuousOn_id,he]

theorem Massive.translation (a b : ℝ) (x : E) :
    D.U a (D.U b x) = D.U (a+b) x := by
  have h : D.U a * D.U b = D.U (a+b) := by
    apply D.clm_law
    intro y
    change D.U a (D.U b (D.base y)) = D.U (a+b) (D.base y)
    refine D.base_dense.induction_on (p:=fun y => D.U a (D.U b (D.base y)) =
      D.U (a+b) (D.base y)) y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro z
    have hc : D.U b (D.base (D.base z)) = D.base (D.U b (D.base z)) :=
      DFunLike.congr_fun (D.commute b (Commute.refl D.base)).eq _
    rw [hc,D.core_action,D.core_action,D.core_action]
    exact DFunLike.congr_fun (D.product a b) z
  exact DFunLike.congr_fun h x

end UV.MassShell
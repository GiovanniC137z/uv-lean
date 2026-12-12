import UV.CTTorusSewLinks

/-! The three Coulomb incidences on either side of a bare line. The
spatial factor is projected on a unit vector even at zero, where the
longitudinal coefficient vanishes. -/
noncomputable section
open scoped RealInnerProductSpace
namespace UV.SectorPlane.CTSew
variable {v₀ : ℝ} (c : GradedGaugeCutoff v₀) (δ : Fin 3 → ℝ) (a : ℝ)
    (x : OrderedTorusTransfer) (s : Bool) (other : GradedScalarEnd)

def sideLine (s : Bool) (other i : GradedScalarEnd) : GradedPhotonLine :=
  if s then .coulomb i other else .coulomb other i

theorem side_coefficient (i : GradedScalarEnd) :
    let p := signed s (orderedTorusMomentum δ x.1)
    let ν := signed s x.2
    incidence c δ a x (sideLine s other i) s = Real.exp (-(a*‖p‖))*i.factor c ‖p‖ ν := by
  cases s <;> simp [incidence,sideLine,signed]

def unit (p : Spatial) (u : UnitVector Spatial) : UnitVector Spatial :=
  if h : p=0 then u else
    ⟨‖p‖⁻¹ • p,by rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem recover (p : Spatial) (u : UnitVector Spatial) : ‖p‖ • (unit p u).val = p := by
  by_cases h : p=0
  · simp [h]
  simp only [unit,dif_neg h,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

theorem scalar_incidence (hv : 0<v₀) (z : ℂ) (X : ThinCurrentPlane) (u : UnitVector Spatial) :
    let p := signed s (orderedTorusMomentum δ x.1)
    let ν := signed s x.2
    let mode := c.measuredMode a ν p z
    let field := (z*thinPlaneWave (thinSpatialPoint ν p) X).re
    let F := fun i => incidence c δ a x (sideLine s other i) s
    Real.exp (-(a*‖p‖))*field - deriv (fun t : ℝ => mode (X+t • thinSpatialPoint 1 0)) 0 =
      F .low * field ∧
    deriv (fun t : ℝ => mode (X+t • thinSpatialPoint 0 u.val)) 0 =
      F .longitudinal * ⟪(unit p u).val,u.val⟫ * field ∧
    mode X = F .endpoint * ((-Complex.I*z)*thinPlaneWave (thinSpatialPoint ν p) X).re := by
  intro p ν mode field F
  have inner : ⟪p,u.val⟫=‖p‖*⟪(unit p u).val,u.val⟫ := by
    rw [←real_inner_smul_left,recover]
  have h (i) : F i = Real.exp (-(a*‖p‖))*i.factor c ‖p‖ ν := side_coefficient c δ a x s other i
  refine ⟨?_,?_,?_⟩
  · have dv := (c.mode_carrier hv a ν p z X 0).deriv
    simp only [zero_smul,add_zero] at dv
    rw [h,GradedScalarEnd.factor]
    unfold mode field
    rw [dv]; ring
  · have dv := (c.mode_spatial a ν p z X u 0).deriv
    simp only [zero_smul,add_zero] at dv
    rw [h,GradedScalarEnd.factor]
    unfold mode field
    rw [dv,inner]; ring
  · rw [h,GradedScalarEnd.factor,←Complex.re_ofReal_mul]
    unfold mode GradedGaugeCutoff.measuredMode
    apply congrArg Complex.re
    push_cast
    ring

theorem transverse_incidence (i j : Fin 3) :
    incidence c δ a x (.transverse i j) s =
      Real.exp (-(a*‖signed s (orderedTorusMomentum δ x.1)‖)) := by
  cases s <;> simp [signed,incidence]

end UV.SectorPlane.CTSew

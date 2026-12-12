import UV.CTFinishJoint
import UV.ContinueOrderedCurrentRootCurvature

/-! The actual radial field as a pair of transfer derivatives in unit
directions. The soft factors below follow from the field itself, even
at zero momentum. The temporal direction cancels before normalizing
the scalar electric insertion. -/

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace UV.SectorPlane

def ctAxis (k : ThinCurrentPlane) : UnitVector ThinCurrentPlane :=
  if h : k = 0 then rootedCarrier else
    ⟨‖k‖⁻¹ • k,by rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem ct_axis_recover (k : ThinCurrentPlane) : ‖k‖ • (ctAxis k).val = k := by
  by_cases h : k = 0
  · simp [h]
  · simp only [ctAxis,dif_neg h,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

def ctTransferDerivative (k d : ThinCurrentPlane) (u : UnitVector ThinCurrentPlane) :=
  deriv (fun t : ℝ => thinPlaneWave (k+t • u.val) d) 0

theorem ct_transfer_derivative (k d : ThinCurrentPlane) (u : UnitVector ThinCurrentPlane) :
    ctTransferDerivative k d u = Complex.I * (⟪u.val,d⟫:ℂ) * thinPlaneWave k d := by
  have hline : HasDerivAt (fun t : ℝ => ⟪k+t • u.val,d⟫) ⟪u.val,d⟫ 0 := by
    simp only [inner_add_left,real_inner_smul_left]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const ⟪u.val,d⟫).const_add ⟪k,d⟫
  rw [ctTransferDerivative,thinPlaneWave]
  simpa only [zero_smul,add_zero,mul_comm (Complex.exp _)] using
    (hline.ofReal_comp.const_mul Complex.I).cexp.deriv

def ctRadialUnit (z : ℂ) (k X : ThinCurrentPlane) (e u : UnitVector ThinCurrentPlane)
    (Y v : ThinCurrentPlane) :=
  ∫ s in (0:ℝ)..1, (s:ℂ)*z*thinPlaneWave k X *
    ((⟪e.val,v⟫:ℂ)*ctTransferDerivative (s • k) (Y-X) u -
      (⟪u.val,v⟫:ℂ)*ctTransferDerivative (s • k) (Y-X) e)

theorem ct_radial_unit_identity (z : ℂ) (k X : ThinCurrentPlane)
    (e u : UnitVector ThinCurrentPlane) (Y v : ThinCurrentPlane) :
    ctRadialUnit z k X e u Y v =
      ∫ s in (0:ℝ)..1, (s:ℂ)*(z*Complex.I*(radialWedge u.val e.val (Y-X) v:ℂ)*
        thinPlaneWave k (X+s • (Y-X))) := by
  apply intervalIntegral.integral_congr
  intro s _
  have he : thinPlaneWave k (X+s • (Y-X)) = thinPlaneWave k X * thinPlaneWave (s • k) (Y-X) := by
    simp only [thinPlaneWave,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      Complex.ofReal_add,mul_add,Complex.exp_add]
  dsimp only
  rw [ct_transfer_derivative,ct_transfer_derivative,he]
  simp only [radialWedge,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem ct_radial_axis (z : ℂ) (k p X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane)
    (Y v : ThinCurrentPlane)
    (hw : radialWedge k e.val (Y-X) v = radialWedge p e.val (Y-X) v) :
    rootedMode z k X e Y v = (‖p‖:ℂ) * ctRadialUnit z k X e (ctAxis p) Y v := by
  have ha : radialWedge p e.val (Y-X) v = ‖p‖ * radialWedge (ctAxis p).val e.val (Y-X) v := by
    calc
      _ = radialWedge (‖p‖ • (ctAxis p).val) e.val (Y-X) v := by rw [ct_axis_recover]
      _ = _ := by simp only [radialWedge,real_inner_smul_left]; ring
  rw [rooted_curvature_integral,ct_radial_unit_identity,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  rw [hw,ha,Complex.ofReal_mul]
  ring

theorem ct_radial_transverse_factor (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane)
    (Y v : ThinCurrentPlane) (hk : ‖k‖ ≤ 1) :
    rootedMode z k X e Y v = (ctSoft (some k):ℂ) * ctRadialUnit z k X e (ctAxis k) Y v := by
  rw [ctSoft,min_eq_right hk]
  exact ct_radial_axis _ _ _ _ _ _ _ rfl

theorem ct_radial_temporal_factor (z : ℂ) (ν : ℝ) (p : Spatial)
    (X Y v : ThinCurrentPlane) (hp : ‖p‖ ≤ 1) :
    rootedMode z (thinSpatialPoint ν p) X rootedCarrier Y v =
      (min 1 ‖p‖:ℝ) • ctRadialUnit z (thinSpatialPoint ν p) X rootedCarrier
        (ctAxis (thinSpatialPoint 0 p)) Y v := by
  have hsp : ‖thinSpatialPoint 0 p‖ = ‖p‖ := by
    have h := thinSpatialPoint_norm_sq 0 p
    nlinarith [norm_nonneg (thinSpatialPoint 0 p),norm_nonneg p]
  rw [ct_radial_axis z _ _ X rootedCarrier Y v (rooted_scalar_wedge ν p _ _),hsp,
    min_eq_right hp,Complex.real_smul]

end UV.SectorPlane

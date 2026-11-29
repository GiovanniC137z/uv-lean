import UV.ContinueOrderedCurrentRootGauge

/-! Curvature bounds and exact cancellation of the root gauge phases on a
charged circuit. The scalar estimate is independent of carrier frequency,
because its temporal contribution to the exterior derivative cancels. -/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace UV.SectorPlane

theorem radial_wedge_bound (k d v : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) :
    |radialWedge k e.val d v| ≤ 2*‖k‖*‖d‖*‖v‖ := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have he (x : ThinCurrentPlane) : |⟪e.val,x⟫| ≤ ‖x‖ := by
    simpa only [e.property,one_mul] using abs_real_inner_le_norm e.val x
  have h := add_le_add (mul_le_mul (abs_real_inner_le_norm k d) (he v) (abs_nonneg _) (by positivity))
    (mul_le_mul (he d) (abs_real_inner_le_norm k v) (abs_nonneg _) (norm_nonneg _))
  exact h.trans_eq (by ring)

theorem rooted_mode_bound (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (Y v : ThinCurrentPlane) :
    ‖rootedMode z k X e Y v‖ ≤ ‖z‖*(2*‖k‖*‖Y-X‖*‖v‖) := by
  have hn : ‖thinPlaneWave k X‖ = 1 := by simp [thinPlaneWave,Complex.norm_exp,Complex.mul_re]
  simp only [rootedMode,norm_mul,Complex.norm_I,mul_one,hn,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (radial_moment_norm _)).trans
    (mul_le_mul_of_nonneg_left (radial_wedge_bound k (Y-X) v e) (norm_nonneg _))

def rootedCarrier : UnitVector ThinCurrentPlane := ⟨thinSpatialPoint 1 0,by
  have h := thinSpatialPoint_norm_sq 1 (0:Spatial)
  simp only [one_pow,norm_zero,zero_pow (by decide : 2≠0),add_zero] at h
  nlinarith [norm_nonneg (thinSpatialPoint 1 (0:Spatial))]⟩

theorem rooted_scalar_wedge (ν : ℝ) (p : Spatial) (d v : ThinCurrentPlane) :
    radialWedge (thinSpatialPoint ν p) rootedCarrier.val d v =
      radialWedge (thinSpatialPoint 0 p) rootedCarrier.val d v := by
  have he : thinSpatialPoint ν p = thinSpatialPoint 0 p + ν • rootedCarrier.val := by
    ext i
    cases i using Fin.cases <;> simp [rootedCarrier,thinSpatialPoint]
  rw [he]
  simp only [radialWedge,inner_add_left,real_inner_smul_left]
  ring

theorem rooted_scalar_bound (z : ℂ) (ν : ℝ) (p : Spatial) (X Y v : ThinCurrentPlane) :
    ‖rootedMode z (thinSpatialPoint ν p) X rootedCarrier Y v‖ ≤ ‖z‖*(2*‖p‖*‖Y-X‖*‖v‖) := by
  let k := thinSpatialPoint ν p
  have hn : ‖thinPlaneWave k X‖ = 1 := by simp [thinPlaneWave,Complex.norm_exp,Complex.mul_re]
  have hsp : ‖thinSpatialPoint 0 p‖ = ‖p‖ := by
    have hh := thinSpatialPoint_norm_sq 0 p
    nlinarith [norm_nonneg (thinSpatialPoint 0 p),norm_nonneg p]
  change ‖rootedMode z k X rootedCarrier Y v‖ ≤ _
  simp only [rootedMode,norm_mul,Complex.norm_I,mul_one,hn,Complex.norm_real,Real.norm_eq_abs]
  rw [show radialWedge k rootedCarrier.val (Y-X) v = _ from rooted_scalar_wedge ν p _ _]
  apply (mul_le_of_le_one_right (by positivity) (radial_moment_norm _)).trans
  exact mul_le_mul_of_nonneg_left (by simpa only [hsp] using radial_wedge_bound (thinSpatialPoint 0 p) (Y-X) v rootedCarrier) (norm_nonneg _)

def rootedOriginalConnection (z : ℂ) (k : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) : WilsonConnection :=
  fun Y => (z*thinPlaneWave k Y).re • innerSL ℝ e.val

def rootedRealGauge (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (Y : ThinCurrentPlane) : ℝ :=
  -(rootSegmentPotential z k X e Y).re

theorem rooted_real_gauge_smooth (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) :
    ContDiff ℝ 1 (rootedRealGauge z k X e) :=
  (Complex.reCLM.contDiff.comp (root_segment_smooth z k X e)).neg

def rootedConnection (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) : WilsonConnection :=
  fun Y => rootedOriginalConnection z k e Y + fderiv ℝ (rootedRealGauge z k X e) Y

theorem rooted_connection_apply (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (Y v : ThinCurrentPlane) :
    rootedConnection z k X e Y v = (rootedMode z k X e Y v).re := by
  let α := rootedRealGauge z k X e
  have hline : HasDerivAt (fun t : ℝ => Y+t • v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add Y
  have h₁ := ((rooted_real_gauge_smooth z k X e).differentiable le_rfl (Y+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
  have h₂ := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (root_segment_direction z k X e Y v)).neg
  have hr : fderiv ℝ α Y v = -(z*(⟪e.val,v⟫:ℂ)*thinPlaneWave k Y-rootedMode z k X e Y v).re := by
    simpa only [zero_smul,add_zero] using h₁.unique h₂
  change (z*thinPlaneWave k Y).re*⟪e.val,v⟫ + fderiv ℝ α Y v = _
  rw [hr,show z*(⟪e.val,v⟫:ℂ)*thinPlaneWave k Y = (⟪e.val,v⟫:ℂ)*(z*thinPlaneWave k Y) by ring,
    Complex.sub_re,Complex.re_ofReal_mul]
  ring

/-- Gauge cancellation takes place at the chosen root before integrating
its position. Intermediate vertices and the path need not be distinct. -/
theorem rooted_loop_gauge (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane)
    (Y : ℕ → ThinCurrentPlane) (n : ℕ) (h : Y n = Y 0) :
    (∑ j ∈ range n, wilsonLineIntegral (rootedConnection z k X e) (Y j) (Y (j+1)-Y j)) =
      ∑ j ∈ range n, wilsonLineIntegral (rootedOriginalConnection z k e) (Y j) (Y (j+1)-Y j) := by
  have hc : Continuous (rootedOriginalConnection z k e) := by unfold rootedOriginalConnection thinPlaneWave; fun_prop
  let α := rootedRealGauge z k X e
  have hseg (j : ℕ) : wilsonLineIntegral (rootedConnection z k X e) (Y j) (Y (j+1)-Y j) =
      wilsonLineIntegral (rootedOriginalConnection z k e) (Y j) (Y (j+1)-Y j) + (α (Y (j+1))-α (Y j)) := by
    have hh := wilson_line_gauge_shift hc (rooted_real_gauge_smooth z k X e) (Y j) (Y (j+1)-Y j)
    simpa only [add_sub_cancel,add_sub_cancel_left,α] using hh
  simp only [hseg,sum_add_distrib]
  rw [sum_range_sub (fun j => α (Y j)),h,sub_self,add_zero]

/-- The surviving field strength is evaluated along the ray itself with
the radial weight s and the original Fourier translation. -/
theorem rooted_curvature_integral (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (Y v : ThinCurrentPlane) :
    rootedMode z k X e Y v =
      ∫ s in (0:ℝ)..1, (s:ℂ)*(z*Complex.I*(radialWedge k e.val (Y-X) v:ℂ)*
        thinPlaneWave k (X+s • (Y-X))) := by
  simp only [rootedMode,radialMoment,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [thinPlaneWave,inner_add_right,real_inner_smul_right,Complex.ofReal_add,Complex.ofReal_mul,
    mul_add,Complex.exp_add]
  ring_nf

end UV.SectorPlane

import UV.ContinueOrderedCurrentModes
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The straight-segment gauge about an arbitrary root on one Euclidean
sector plane. Its actual directional derivative gives the curvature-weighted
radial connection on each scalar or transverse Fourier mode. -/

noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace UV.SectorPlane

def radialOsc (u : ℝ) : ℂ := ∫ s in (0:ℝ)..1, Complex.exp (Complex.I*(u:ℂ)*(s:ℂ))

def radialMoment (u : ℝ) : ℂ := ∫ s in (0:ℝ)..1, (s:ℂ)*Complex.exp (Complex.I*(u:ℂ)*(s:ℂ))

theorem radial_moment_continuous : Continuous radialMoment := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : ℝ × ℝ => (z.2:ℂ)*Complex.exp (Complex.I*(z.1:ℂ)*(z.2:ℂ)))
  fun_prop

theorem radial_osc_deriv (u : ℝ) : HasDerivAt radialOsc (Complex.I*radialMoment u) u := by
  let F := fun (x s : ℝ) => Complex.exp (Complex.I*(x:ℂ)*(s:ℂ))
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hc (x : ℝ) : Continuous (F x) := by dsimp [F]; fun_prop
  have hd (s x : ℝ) : HasDerivAt (fun r : ℝ => F r s) (Complex.I*((s:ℂ)*F x s)) x := by
    have h := (((hasDerivAt_id (x:ℂ)).const_mul Complex.I).mul_const (s:ℂ)).cexp.comp_ofReal
    convert h using 1
    dsimp [F]
    ring
  have hn (x s : ℝ) : ‖F x s‖ = 1 := by simp [F,Complex.norm_exp,Complex.mul_re]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (μ := μ) (x₀ := u)
    (F' := fun x s => Complex.I*((s:ℂ)*F x s)) (bound := fun s => |s|) (ε := 1) zero_lt_one
    (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    ((hc u).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.mul (hc u))).aestronglyMeasurable)
    (Eventually.of_forall fun s x _ => by simp only [norm_mul,Complex.norm_I,one_mul,hn,mul_one,Complex.norm_real,Real.norm_eq_abs,le_refl])
    (continuous_abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun s x _ => hd s x)
  change HasDerivAt (fun t => radialOsc t) _ _
  simpa only [radialOsc,radialMoment,intervalIntegral.integral_of_le zero_le_one,integral_const_mul,F,μ] using h.2

theorem radial_osc_smooth_one : ContDiff ℝ 1 radialOsc := by
  apply contDiff_one_iff_deriv.mpr
  exact ⟨fun x => (radial_osc_deriv x).differentiableAt,by
    simp_rw [show deriv radialOsc = fun u => Complex.I*radialMoment u from funext fun u => (radial_osc_deriv u).deriv]
    exact continuous_const.mul radial_moment_continuous⟩

theorem radial_endpoint_identity (u : ℝ) :
    Complex.exp (Complex.I*(u:ℂ)) = radialOsc u + Complex.I*(u:ℂ)*radialMoment u := by
  let F := fun (s : ℝ) => Complex.exp (Complex.I*(u:ℂ)*(s:ℂ))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ => (s:ℂ)*F s)
      (F x + (Complex.I*(u:ℂ))*((x:ℂ)*F x)) x := by
    have h := ((hasDerivAt_id (x:ℂ)).mul (((hasDerivAt_id (x:ℂ)).const_mul (Complex.I*(u:ℂ))).cexp)).comp_ofReal
    convert h using 1
    dsimp [F]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((hc.add (continuous_const.mul (Complex.continuous_ofReal.mul hc))).intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((continuous_const.mul (Complex.continuous_ofReal.mul hc)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hi
  simpa only [F,Complex.ofReal_one,Complex.ofReal_zero,one_mul,mul_one,zero_mul,sub_zero,radialOsc,radialMoment] using hi.symm

theorem radial_moment_norm (u : ℝ) : ‖radialMoment u‖ ≤ 1 := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) _).trans_eq (by norm_num)
  intro s hs
  rw [norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [uIoc_of_le zero_le_one] at hs
  exact (abs_of_nonneg hs.1.le).le.trans hs.2

def rootSegmentPotential (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (Y : ThinCurrentPlane) : ℂ :=
  z*(⟪e.val,Y-X⟫:ℂ)*thinPlaneWave k X*radialOsc ⟪k,Y-X⟫

theorem root_segment_is_integral (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (Y : ThinCurrentPlane) :
    rootSegmentPotential z k X e Y = ∫ s in (0:ℝ)..1, z*(⟪e.val,Y-X⟫:ℂ)*thinPlaneWave k (X+s • (Y-X)) := by
  simp only [rootSegmentPotential,radialOsc,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [thinPlaneWave,inner_add_right,real_inner_smul_right,Complex.ofReal_add,Complex.ofReal_mul,
    mul_add,Complex.exp_add]
  ring_nf

theorem root_segment_smooth (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) :
    ContDiff ℝ 1 (rootSegmentPotential z k X e) := by
  unfold rootSegmentPotential
  have hb (b : ThinCurrentPlane) : ContDiff ℝ 1 (fun y => ⟪b,y-X⟫) :=
    (innerSL ℝ b).contDiff.comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hb e.val))).mul contDiff_const).mul
    (radial_osc_smooth_one.comp (hb k))

def radialWedge (k e d v : ThinCurrentPlane) : ℝ := ⟪k,d⟫*⟪e,v⟫-⟪e,d⟫*⟪k,v⟫

def rootedMode (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (Y v : ThinCurrentPlane) : ℂ :=
  z*Complex.I*(radialWedge k e.val (Y-X) v:ℂ)*thinPlaneWave k X*radialMoment ⟪k,Y-X⟫

/-- Subtracting the derivative of the actual root-segment integral produces
the curvature insertion integrated along that same segment. -/
theorem root_segment_direction (z : ℂ) (k X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (Y v : ThinCurrentPlane) :
    HasDerivAt (fun t : ℝ => rootSegmentPotential z k X e (Y+t • v))
      (z*(⟪e.val,v⟫:ℂ)*thinPlaneWave k Y - rootedMode z k X e Y v) 0 := by
  let d := Y-X
  have hw : thinPlaneWave k Y = thinPlaneWave k X*Complex.exp (Complex.I*(⟪k,d⟫:ℂ)) := by
    rw [thinPlaneWave,thinPlaneWave,←Complex.exp_add]
    congr 1
    simp only [d,inner_sub_right,Complex.ofReal_sub]
    ring
  have he (b : ThinCurrentPlane) (t : ℝ) : ⟪b,Y+t • v-X⟫ = ⟪b,d⟫+t*⟪b,v⟫ := by
    simp only [d,inner_sub_right,inner_add_right,real_inner_smul_right]; ring
  have hline (b : ThinCurrentPlane) : HasDerivAt (fun t : ℝ => ⟪b,d⟫+t*⟪b,v⟫) ⟪b,v⟫ 0 := by
    simpa only [one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const ⟪b,v⟫).const_add ⟪b,d⟫
  have hr := (radial_osc_deriv (⟪k,d⟫+(0:ℝ)*⟪k,v⟫)).scomp 0 (hline k)
  have h := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hline e.val)).const_mul z).mul_const
    (thinPlaneWave k X)).mul hr
  simp only [rootSegmentPotential,he]
  apply h.congr_deriv
  rw [hw,radial_endpoint_identity]
  simp only [rootedMode,radialWedge,Complex.ofReal_sub,Complex.ofReal_mul,d,zero_mul,add_zero,
    Complex.ofRealCLM_apply,Function.comp_apply,Complex.real_smul]
  ring

end UV.SectorPlane

import UV.CTRootedRadialLine
import UV.CTOpenMeasurable

/-! A normalized field observation with both momenta varying measurably.
At zero momentum the axis is the prescribed unit carrier. The radial
integral uses the joint measurable wave on the full interpolation segment.
The resulting bounds are uniform also across the soft-mode switch. -/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace UV.SectorPlane

variable {Q : Type*} [MeasurableSpace Q]

theorem ct_observe_axis (p : Q → ThinCurrentPlane) (hp : Measurable p) :
    Measurable (fun s => (ctAxis (p s)).val) := by
  have he : (fun s => (ctAxis (p s)).val) =
      (fun s => if p s = 0 then rootedCarrier.val else ‖p s‖⁻¹ • p s) := by
    funext s
    by_cases h : p s = 0 <;> simp [ctAxis,h]
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun hp measurable_const) measurable_const
    (hp.norm.inv.smul hp)

private theorem ct_observe_raw (k u : Q → ThinCurrentPlane) (hk : Measurable k)
    (hu : Measurable u) (z : ℂ) (Y h : ThinCurrentPlane) :
    Measurable (fun s => z*(⟪u s,h⟫:ℂ)*thinPlaneWave (k s) Y) := by
  have hc : Continuous (fun w : ThinCurrentPlane × ThinCurrentPlane =>
      z*(⟪w.2,h⟫:ℂ)*thinPlaneWave w.1 Y) := by
    unfold thinPlaneWave
    fun_prop
  simpa only [Function.comp_def] using hc.measurable.comp (hk.prodMk hu)

theorem ct_observe_raw_axis (k p : Q → ThinCurrentPlane) (hk : Measurable k)
    (hp : Measurable p) (z : ℂ) (Y h : ThinCurrentPlane) :
    CTBound (fun s => ctRawMode z (k s) (ctAxis (p s)) Y h) := by
  refine ⟨ct_observe_raw _ _ hk (ct_observe_axis p hp) z Y h, ‖z‖*‖h‖,fun s => ?_⟩
  have hw : ‖thinPlaneWave (k s) Y‖ = 1 := by
    simp [thinPlaneWave,Complex.norm_exp,Complex.mul_re]
  simp only [ctRawMode,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [(ctAxis (p s)).property,one_mul] using
    abs_real_inner_le_norm (ctAxis (p s)).val h

private theorem ct_observe_radial (k p : Q → ThinCurrentPlane) (hk : Measurable k)
    (hp : Measurable p) (z : ℂ) (e : UnitVector ThinCurrentPlane) (X Y h : ThinCurrentPlane) :
    Measurable (fun s => ctRadialUnit z (k s) X e (ctAxis (p s)) Y h) := by
  let F := fun w : (ThinCurrentPlane × ThinCurrentPlane) × ℝ =>
    (w.2:ℂ)*(z*Complex.I*(radialWedge w.1.2 e.val (Y-X) h:ℂ)*
      thinPlaneWave w.1.1 (X+w.2 • (Y-X)))
  have hc : Continuous F := by
    unfold F radialWedge thinPlaneWave
    fun_prop
  have hm : Measurable (fun w : Q × ℝ => F ((k w.1,(ctAxis (p w.1)).val),w.2)) :=
    hc.measurable.comp (((hk.prodMk (ct_observe_axis p hp)).comp measurable_fst).prodMk
      measurable_snd)
  simp_rw [ct_radial_unit_identity,intervalIntegral.integral_of_le zero_le_one]
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

theorem ct_observe_normalized (k p : Q → ThinCurrentPlane) (hk : Measurable k)
    (hp : Measurable p) (z : ℂ) (e : UnitVector ThinCurrentPlane) (X Y h : ThinCurrentPlane) :
    CTBound (fun s => ctNormalizedMode z (k s) (p s) X e Y h) := by
  refine ⟨?_, ‖z‖*((1+2*‖Y-X‖)*‖h‖),fun s => ct_normalized_bound z (k s) (p s) X e Y h⟩
  simp only [ctNormalizedMode,ite_apply]
  exact Measurable.ite (measurableSet_le hp.norm measurable_const)
    (ct_observe_radial k p hk hp z e X Y h)
    (ct_observe_raw k (fun _ => e.val) hk measurable_const z Y h)

theorem ct_observe_components {f : Q → ℂ} (h : CTBound f) :
    CTBound (fun s => (f s).re) ∧ CTBound (fun s => (f s).im) := by
  obtain ⟨hf,B,hB⟩ := h
  exact ⟨⟨Complex.continuous_re.measurable.comp hf,B,
    fun s => (Complex.abs_re_le_norm (f s)).trans (hB s)⟩,
    ⟨Complex.continuous_im.measurable.comp hf,B,
    fun s => (Complex.abs_im_le_norm (f s)).trans (hB s)⟩⟩

end UV.SectorPlane

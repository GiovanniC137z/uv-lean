import UV.ContinueTwoBandGradedGauge
import UV.ContinueWilsonGaugeLink
import UV.ContinueOrderedCurrent

/-! The measured temporal gauge primitive on an actual Fourier mode of
the locked plane. Its real phase acts on every equal-charge slot; the
carrier and arbitrary unit spatial directions give the two parts of
the Coulomb completion. -/

noncomputable section
open Complex
open scoped RealInnerProductSpace ContDiff

namespace UV.SectorPlane

def GradedGaugeCutoff.measuredMode {v : ℝ} (c : GradedGaugeCutoff v) (a ν : ℝ) (p : Spatial)
    (z : ℂ) (x : ThinCurrentPlane) : ℝ :=
  ((-I*(c.theta ν/ν:ℝ)*(Real.exp (-(a*‖p‖)):ℝ)*z) * thinPlaneWave (thinSpatialPoint ν p) x).re

theorem GradedGaugeCutoff.mode_smooth {v : ℝ} (c : GradedGaugeCutoff v) (a ν : ℝ) (p : Spatial)
    (z : ℂ) : ContDiff ℝ ∞ (c.measuredMode a ν p z)  := by
  let K := -I*(c.theta ν/ν:ℝ)*(Real.exp (-(a*‖p‖)):ℝ)*z
  let f := fun x => K*thinPlaneWave (thinSpatialPoint ν p) x
  let L := Complex.ofRealCLM.comp (innerSL ℝ (thinSpatialPoint ν p))
  have hL : ContDiff ℝ ∞ L := L.contDiff
  exact Complex.reCLM.contDiff.comp (f := f) (show ContDiff ℝ ∞ (fun x => K*exp (I*L x)) by fun_prop)

private theorem graded_mode_deriv (q x d : ThinCurrentPlane) (t : ℝ) :
    HasDerivAt (fun s => thinPlaneWave q (x+s • d)) (I*(⟪q,d⟫:ℂ)*thinPlaneWave q (x+t • d)) t := by
  let A := I*(⟪q,d⟫:ℂ)
  have he (s : ℝ) : thinPlaneWave q (x+s • d) = exp (I*(⟪q,x⟫:ℂ)+(s:ℂ)*A) := by
    unfold thinPlaneWave
    rw [inner_add_right,real_inner_smul_right]
    push_cast
    dsimp [A]; ring_nf
  simp_rw [he]
  simpa only [one_mul,mul_comm] using ((((hasDerivAt_id (t:ℂ)).mul_const A).const_add _).cexp).comp_ofReal

theorem GradedGaugeCutoff.mode_direction {v : ℝ} (c : GradedGaugeCutoff v) (a ν : ℝ) (p : Spatial)
    (z : ℂ) (x d : ThinCurrentPlane) (t : ℝ) :
    HasDerivAt (fun s => c.measuredMode a ν p z (x+s • d))
      ((c.theta ν/ν)*⟪thinSpatialPoint ν p,d⟫*Real.exp (-(a*‖p‖))*
        (z*thinPlaneWave (thinSpatialPoint ν p) (x+t • d)).re) t := by
  let K := -I*(c.theta ν/ν:ℝ)*(Real.exp (-(a*‖p‖)):ℝ)*z
  let q := thinSpatialPoint ν p
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((graded_mode_deriv q x d t).const_mul K)
  apply h.congr_deriv
  change (K*(I*(⟪q,d⟫:ℂ)*thinPlaneWave q (x+t • d))).re = _
  have he : K*(I*(⟪q,d⟫:ℂ)*thinPlaneWave q (x+t • d)) =
      (((c.theta ν/ν)*⟪q,d⟫*Real.exp (-(a*‖p‖)):ℝ):ℂ)*(z*thinPlaneWave q (x+t • d)) := by
    dsimp [K]
    push_cast
    ring_nf
    simp [I_sq]
  rw [he,Complex.re_ofReal_mul]

theorem GradedGaugeCutoff.mode_carrier {v : ℝ} (c : GradedGaugeCutoff v) (hv : 0<v)
    (a ν : ℝ) (p : Spatial) (z : ℂ) (x : ThinCurrentPlane) (t : ℝ) :
    let e := thinSpatialPoint 1 0
    HasDerivAt (fun s => c.measuredMode a ν p z (x+s • e))
      (c.theta ν*Real.exp (-(a*‖p‖))*(z*thinPlaneWave (thinSpatialPoint ν p) (x+t • e)).re) t := by
  intro e
  have h := c.mode_direction a ν p z x e t
  simp only [e,OrderedTwoBandPath.carrier_inner,mul_one,inner_zero_right,add_zero] at h
  simpa only [mul_comm (c.theta ν/ν) ν,(c.primitive hv ν).1] using h

theorem GradedGaugeCutoff.mode_spatial {v : ℝ} (c : GradedGaugeCutoff v) (a ν : ℝ) (p : Spatial)
    (z : ℂ) (x : ThinCurrentPlane) (u : UnitVector Spatial) (t : ℝ) :
    let e := thinSpatialPoint 0 u.val
    HasDerivAt (fun s => c.measuredMode a ν p z (x+s • e))
      ((c.theta ν/ν)*⟪p,u.val⟫*Real.exp (-(a*‖p‖))*(z*thinPlaneWave (thinSpatialPoint ν p) (x+t • e)).re) t := by
  intro e
  simpa only [e,OrderedTwoBandPath.carrier_inner,mul_zero,zero_add] using c.mode_direction a ν p z x e t

/-- The straight links pick up their two endpoint phases for the explicit
real measured primitive, including the zero-frequency case. -/
theorem GradedGaugeCutoff.mode_wilson {v : ℝ} (c : GradedGaugeCutoff v) (a ν : ℝ) (p : Spatial)
    (z : ℂ) {B : WilsonConnection} (hB : Continuous B) (x d : ThinCurrentPlane) :
    let α := c.measuredMode a ν p z
    wilsonLinkPhase (fun y => B y+fderiv ℝ α y) x d =
      (wilsonGaugePhase α x)⁻¹*wilsonLinkPhase B x d*wilsonGaugePhase α (x+d) :=
  wilson_link_gauge_covariant hB ((c.mode_smooth a ν p z).of_le (by norm_num)) x d

/-- Local carrier connection on an arbitrary equal-charge complex slot
space. With the indicated sign, conjugation removes the derivative of the
phase, leaving exactly the low-frequency scalar coefficient. -/
theorem graded_carrier_gauge_conjugacy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ → ℝ} {ψ : ℝ → E} {s α' φ : ℝ} {ψ' : E}
    (hα : HasDerivAt α α' s) (hψ : HasDerivAt ψ ψ' s) :
    let U := fun t => exp (-I*(α t:ℂ))
    deriv (fun t => U t • ψ t) s + (I*(φ:ℂ)) • (U s • ψ s) =
      U s • (ψ' + (I*((φ-α':ℝ):ℂ)) • ψ s) := by
  intro U
  have he : HasDerivAt (fun t => U t) (U s*(-I*(α':ℂ))) s := by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hα).const_mul (-I)
    exact hd.cexp
  change deriv (U • ψ) s + _ = _
  rw [(he.smul hψ).deriv,smul_add,smul_smul,smul_smul,add_assoc,←add_smul]
  congr 2
  push_cast
  ring

end UV.SectorPlane

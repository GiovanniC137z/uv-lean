import UV.HarmonicPhotonCut
import UV.ContinueNormalLegProfile

/-! The fixed-boundary-value mass-derivative cut in cross-section units.
Only its common external photon readouts have been stripped. -/
noncomputable section
namespace UV.HarmonicExit
open PauliCut HelicityCut Real MeasureTheory
open scoped Interval

def bornCross (m E α v : ℝ) := (4*π*α^2/(4*E^2))*photon m E v

theorem born_integral {m E v : ℝ} (hm : 0<m) (he : 0<E) (hv : 0≤v)
    (h : m^2+v<E^2) (α : ℝ) :
    (∫ z in (-1:ℝ)..1,(4*π*α^2/(4*E^2))*angular (beta m E v) z)=bornCross m E α v := by
  rw [intervalIntegral.integral_const_mul]
  have bp : 0<beta m E v := sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (sq_pos_of_pos he)).mpr h))
  have sq := beta_sq he h.le
  have := div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) hv) (sq_pos_of_pos he)
  exact congrArg (_ * ·) (angular_integral bp (by nlinarith))

def mark {n : ℕ} (i : Fin n) (L v : ℝ) :=
  Complex.normSq (normalShellCharacteristic (EuclideanSpace.single i (L*sqrt v)))

theorem mark_continuous {n : ℕ} (i : Fin n) (L : ℝ) : Continuous (mark i L) := by
  unfold mark
  apply Complex.continuous_normSq.comp
  apply normal_shell_characteristic_continuous.comp
  have same (v : ℝ) : EuclideanSpace.single i (L*sqrt v) = (L*sqrt v) • EuclideanSpace.single i (1:ℝ) := by
    ext j; simp [EuclideanSpace.single_apply]
  simp_rw [same]; fun_prop

/-- The derivative under the integral is that of the integrated physical
cross section. Its integrability includes the upper mass endpoint. -/
theorem signed_forward_cut {m E : ℝ} (hm : 0<m) (he : m<E)
    {n : ℕ} (i : Fin n) (L α : ℝ) :
    let S := 4*E^2
    let b := mark i L
    let U := S/4-m^2
    let D := fun v => 2*(beta m E v)^2*rapidity (beta m E v)-2*beta m E v-1/beta m E v
    IntervalIntegrable (fun v => b v*(-deriv (bornCross m E α) v)) volume 0 U ∧
    (∫ v in 0..U,b v*(-deriv (bornCross m E α) v)) =
      -(16*π*α^2)/S^2*(∫ v in 0..U,b v*D v) := by
  intro S b U D
  let c := 4*π*α^2/S
  have h := photon_on hm he
  have u : U=E^2-m^2 := by dsimp [U,S]; ring
  have up : 0<U := u ▸ sub_pos.mpr ((sq_lt_sq₀ hm.le (hm.trans he).le).mpr he)
  have db (v : ℝ) (hv : v∈Set.Ioo 0 U) : -deriv (bornCross m E α) v=c*photonLoss m E v := by
    rw [u] at hv
    have dn := (h.differential v hv).neg
    have dp : HasDerivAt (photon m E) (-photonLoss m E v) v := by simpa only [Pi.neg_def,neg_neg] using dn
    change -deriv (fun x => c*photon m E x) v=_
    rw [(dp.const_mul c).deriv]; ring
  have ae : (fun v => b v*(-deriv (bornCross m E α) v)) =ᵐ[volume.restrict (Set.uIoc 0 U)]
      (fun v => c*(b v*photonLoss m E v)) := by
    rw [Set.uIoc_of_le up.le,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with v hv
    rw [db v hv]; ring
  have gi : IntervalIntegrable (photonLoss m E) volume 0 U := u ▸ h.integrable
  have weighted := (gi.continuousOn_mul (mark_continuous i L).continuousOn).const_mul c
  refine ⟨weighted.congr_ae ae.symm,?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict ae, intervalIntegral.integral_const_mul]
  have ident : (fun v => b v*photonLoss m E v) = fun v => (-1/E^2)*(b v*D v) := by
    funext v; dsimp [D,photonLoss]; ring
  rw [ident,intervalIntegral.integral_const_mul]
  dsimp [c,S]; ring

/-- In the physical harmonic preparation R=m both specified normalized
channels meet the open-pair weight up to S=8m², then undershoot it. -/
theorem harmonic_optical_window {m E : ℝ} (hm : 0<m) (he : m<E) :
    let U := E^2-m^2
    let S := 4*E^2
    (S≤8*m^2 → closedCut (m^2) U (massLoss m E 1 0)=dirac m E 0 ∧
      closedCut (m^2) U (photonLoss m E)=photon m E 0) ∧
    (8*m^2<S → closedCut (m^2) U (massLoss m E 1 0)<dirac m E 0 ∧
      closedCut (m^2) U (photonLoss m E)<photon m E 0) := by
  intro U S
  have d := channel_cut hm he (sq_pos_of_pos hm) (dirac_on hm he)
  have p := channel_cut hm he (sq_pos_of_pos hm) (photon_on hm he)
  constructor
  · intro low; have inside : E^2-m^2≤m^2 := by dsimp [S] at low; linarith
    exact ⟨d.2.1 inside,p.2.1 inside⟩
  · intro high; have outside : m^2<E^2-m^2 := by dsimp [S] at high; linarith
    exact ⟨d.2.2 outside,p.2.2 outside⟩

end UV.HarmonicExit

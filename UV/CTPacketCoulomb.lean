import UV.CTPhotonEnvelope
import UV.ContinueOrderedCurrentRootCurvature

/-! Companion observations to the continuum charged-endpoint theorem.
A nonzero direct Coulomb exchange has a genuine forward singularity.
For a straight neutral return the rooted connection vanishes on the tangent. -/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology RealInnerProductSpace
namespace UV.SectorPlane

open private inverse_integrable from UV.CTPhotonEnvelope

/-- Direct interaction with both harmonic factors. The expression uses
total division, and its pointwise assertion is on the punctured space. -/
def directCoulomb (q₁ q₂ a : ℝ) (p : Spatial) : ℝ :=
  q₁*q₂ * |exp (-(a*‖p‖))|^2 / ‖p‖^2

private theorem directCoulomb_eq (q₁ q₂ a : ℝ) (p : Spatial) :
    directCoulomb q₁ q₂ a p = q₁*q₂ * (exp (-(2*a*‖p‖)) * (‖p‖⁻¹)^2) := by
  unfold directCoulomb
  rw [abs_of_pos (exp_pos _),sq,← exp_add,show -(a*‖p‖) + -(a*‖p‖) = -(2*a*‖p‖) by ring,inv_pow]
  ring

theorem direct_coulomb_forward {q₁ q₂ : ℝ} (h₁ : q₁≠0) (h₂ : q₂≠0) (a : ℝ) :
    Tendsto (fun p => |directCoulomb q₁ q₂ a p|) (𝓝[≠] (0:Spatial)) atTop := by
  have h : Tendsto (fun p : Spatial => exp (-(2*a*‖p‖))) (𝓝[≠] 0) (𝓝 1) := by
    simpa using Real.continuous_exp.continuousAt.tendsto.comp ((continuous_norm.continuousWithinAt.tendsto :
      Tendsto (fun p : Spatial => ‖p‖) (𝓝[≠] 0) (𝓝 ‖(0:Spatial)‖)).const_mul (2*a)).neg
  have d : Tendsto (fun p : Spatial => (‖p‖⁻¹)^2) (𝓝[≠] 0) atTop :=
    (tendsto_pow_atTop (by decide : 2≠0)).comp (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  apply ((h.pos_mul_atTop zero_lt_one d).const_mul_atTop (abs_pos.mpr (mul_ne_zero h₁ h₂))).congr
  intro p
  rw [directCoulomb_eq,abs_mul (q₁*q₂),abs_of_nonneg (by positivity : 0 ≤ exp (-(2*a*‖p‖)) * (‖p‖⁻¹)^2)]

theorem direct_coulomb_packet (q₁ q₂ : ℝ) {a : ℝ} (ha : 0<a) {φ : Spatial → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => φ p * (directCoulomb q₁ q₂ a p : ℂ)) := by
  have h : Integrable (directCoulomb q₁ q₂ a) := by
    simp_rw [show directCoulomb q₁ q₂ a = _ from funext (directCoulomb_eq q₁ q₂ a)]
    exact (inverse_integrable (by positivity : 0<2*a) (b:=2) le_rfl).const_mul _
  exact h.ofReal.bdd_mul hφ.aestronglyMeasurable (hc.exists_bound_of_continuous hφ)

/-- Every rooted mode vanishes on the straight tangent, even for
coincident endpoints. Hence its Abelian Wilson return is the unit phase. -/
theorem straight_rooted_return (z : ℂ) (k X d : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) :
    (∀ t : ℝ, rootedMode z k X e (X+t • d) d = 0) ∧
    wilsonLineIntegral (rootedConnection z k X e) X d = 0 ∧
    wilsonLinkPhase (rootedConnection z k X e) X d = 1 := by
  have h (t : ℝ) : rootedMode z k X e (X+t • d) d = 0 := by
    have w : radialWedge k e.val (t • d) d = 0 := by
      simp only [radialWedge,real_inner_smul_right]
      ring
    simp [rootedMode,add_sub_cancel_left,w]
  have l : wilsonLineIntegral (rootedConnection z k X e) X d = 0 := by
    simp [wilsonLineIntegral,rooted_connection_apply,h]
  exact ⟨h,l,by simp [wilsonLinkPhase,l]⟩

/-- A kernel with the inverse endpoint transformation has a gauge-invariant
neutral readout when multiplied by the specified straight transporter. -/
theorem straight_neutral_invariant {B : WilsonConnection} (hB : Continuous B)
    {α : OSFourSpace → ℝ} (hα : ContDiff ℝ 1 α) (x d : OSFourSpace)
    (K : WilsonConnection → ℂ)
    (hk : K (fun y => B y+fderiv ℝ α y) =
      (wilsonGaugePhase α (x+d))⁻¹ * K B * wilsonGaugePhase α x) :
    K (fun y => B y+fderiv ℝ α y) * wilsonLinkPhase (fun y => B y+fderiv ℝ α y) x d =
      K B * wilsonLinkPhase B x d := by
  rw [hk,wilson_link_gauge_covariant hB hα]
  have h (y) : wilsonGaugePhase α y ≠ 0 := Complex.exp_ne_zero _
  field_simp [h]

end UV.SectorPlane

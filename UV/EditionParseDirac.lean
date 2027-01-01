import UV.EditionParseEnergy
import UV.EditionAngularBoost

/-! First moment of the actual single-mark Dirac pair, in the
invariant-mass normalization before spatial photon readout. -/
noncomputable section
namespace UV.EditionParse
open MeasureTheory Set Real AngularWilson DiracTransfer
open scoped ENNReal

def bareDirac (m s : ℝ) :=
  (1+2*m^2/s)*√(1-4*m^2/s)/(12*π^2)

theorem bare_bound {m s : ℝ} (hm : 0 < m) (hs : 4*m^2 < s) :
    bareDirac m s ≤ 1/(12*π^2) := by
  have hp : 0 < s := lt_trans (by positivity) hs
  have hq : 0 ≤ 1-4*m^2/s := sub_nonneg.mpr ((div_le_one hp).mpr hs.le)
  let u := m^2/s
  have hu : 0 ≤ u := by unfold u; positivity
  unfold bareDirac
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sq_le_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow,sq_sqrt hq, mul_div_assoc,mul_div_assoc]
  change (1+2*u)^2 * (1-4*u) ≤ 1^2
  nlinarith [show 0 ≤ u^3 by positivity]

theorem dirac_first_moment {m L : ℝ} (hm : 0 < m) (hL : m*L=1) :
    IntegrableOn (fun s => s * rho L m s) (Ioi (4*m^2)) ∧
    (∫ s in Ioi (4*m^2), s * rho L m s) ≤
      m^4/(3*π^2) * (∫ y in Ioi 0,(2+y)*χ 246 y^2) ∧
    m^4/(3*π^2) * (∫ y in Ioi 0,(2+y)*χ 246 y^2) < 9*m^4 := by
  have he (s : ℝ) :
      s * bareDirac m s * χ 246 (argument m s)^2 = s * rho L m s := by
    have hl : L = m⁻¹ := by field_simp; linarith
    rw [rho,lightMark,show -s*(1+-s/(4*m^2))=s*(s/(4*m^2)-1) by ring,hl]
    change s * bareDirac m s * χ 246 (argument m s)^2 =
       s * ((1+2*m^2/s)*√(1-4*m^2/s)*χ 246 (argument m s)^2/(12*π^2))
    unfold bareDirac
    ring
  obtain ⟨h,hstrict⟩ := first_moment_strict hm (ρ:=bareDirac m) (fun _ hs => bare_bound hm hs)
  simp_rw [he] at h
  have hn : ∀ᵐ s ∂volume.restrict (Ioi (4*m^2)), 0 ≤ s * rho L m s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp : 0 < s := lt_trans (by positivity) (mem_Ioi.mp hs)
    unfold rho
    positivity
  have hi : IntegrableOn (fun s => s * rho L m s) (Ioi (4*m^2)) := by
    refine ⟨?_,(hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
    have hc := ball_cont
    unfold rho lightMark
    fun_prop
  refine ⟨hi,?_,hstrict⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  have hp : 0 ≤ ∫ y in Ioi 0,(2+y)*χ 246 y^2 :=
    setIntegral_nonneg measurableSet_Ioi (fun y hy => by have := mem_Ioi.mp hy; positivity)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end UV.EditionParse

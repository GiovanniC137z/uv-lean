import UV.HeatLinkGraphDepth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Independent Schwinger windows for actual sewn transverse photons,
with a common geometry for all edges. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkDeterminant
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

def window (δ : ℝ) (p : OSFourSpace) := 1-exp (-(δ*‖p‖^2))

theorem full_proper_time {p : OSFourSpace} (hp : p≠0) :
    (∫ t : ℝ in Ioi 0, exp (-(t*‖p‖^2))) = (‖p‖^2)⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hp))) 0
  simp only [mul_zero,exp_zero,neg_div_neg_eq,one_div] at h
  exact h ▸ by congr 1; funext t; rw [neg_mul,mul_comm]

/-- Equality for all modes, including the deleted zero mode where the
Maxwell line is defined to vanish. -/
theorem short_proper_time (δ : ℝ) (p : OSFourSpace) :
    ‖p‖^2 * (∫ t in (0:ℝ)..δ, exp (-(t*‖p‖^2))) = window δ p := by
  let v := ‖p‖^2
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => exp (-(x*v))) (-v*exp (-(t*v))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).mul_const v).neg.exp)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := δ) (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => -v*exp (-(t*v))) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at he
  simp only [zero_mul,neg_zero,exp_zero] at he
  change v * _ = 1-exp (-(δ*v))
  linarith only [he]

theorem window_bounds {δ : ℝ} (hδ : 0≤δ) (p : OSFourSpace) :
    0≤window δ p ∧ window δ p≤δ*‖p‖^2 := by
  unfold window
  constructor
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ (sq_nonneg _))))
  · linarith [Real.add_one_le_exp (-(δ*‖p‖^2))]

/-- Shortening any finite set of actual photon proper times multiplies the
unsliced Fourier term by the product of these dimensionless factors. -/
def restrictedMass {G b} (R : Routing G b) (m σ r : ℝ) (E : Finset (Fin G.photons))
    (δ : Fin G.photons → ℝ) (z : G.Modes b) :=
  ‖R.term m σ r z‖ * ∏ i ∈ E, window (δ i) (z.1 i)

/-- Exact splitting of the two endpoint attenuations. The charged
blocks do not depend on the photon smoothing height at fixed width. -/
theorem graph_height_split {G b} (R : Routing G b) (m σ r : ℝ) (z : G.Modes b) :
    R.term m σ r z = ((∏ i, exp (-(r*‖(z.1 i:OSFourSpace)‖)) : ℝ):ℂ)*R.term m σ (r/2) z := by
  have hp (p : OSFourSpace) : photon r p = exp (-(r*‖p‖))*photon (r/2) p := by
    dsimp [photon]
    rw [mul_div_assoc',←exp_add]; congr 2; ring
  simp only [Routing.term,wilsonJointFactors,Routing.outer]
  simp_rw [hp]
  rw [Complex.ofReal_prod]
  have he (i : Fin G.photons) :
      ((wilsonTransverseEntry (R.photonTests i).incoming (R.photonTests i).outgoing (z.1 i) *
        (exp (-(r*‖(z.1 i:OSFourSpace)‖)) * photon (r/2) (z.1 i)):ℝ):ℂ) =
      (exp (-(r*‖(z.1 i:OSFourSpace)‖)):ℂ) * ((wilsonTransverseEntry (R.photonTests i).incoming
        (R.photonTests i).outgoing (z.1 i)*photon (r/2) (z.1 i):ℝ):ℂ) := by push_cast; ring
  simp_rw [he,Finset.prod_mul_distrib]
  ring

private theorem absorb_polynomial {r x : ℝ} (hr : 0<r) (h1 : r≤1) (hx : 0≤x) (n : ℕ) :
    (1+x)^n*exp (-(r*x)) ≤ exp 1 * (n.factorial:ℝ)/r^n := by
  have h := pow_mul_exp_neg_le hr (show 0≤1+x by linarith) n
  calc
    _ = exp r*((1+x)^n*exp (-(r*(1+x)))) := by
      rw [mul_left_comm,←exp_add]; congr 2; ring
    _ ≤ exp 1*((n.factorial:ℝ)/r^n) := mul_le_mul (exp_le_exp.mpr h1) h (by positivity) (exp_pos _).le
    _ = _ := by ring

def photonMoment (M : ℕ) {G : Shape} {b : NormalReciprocalBasis} (p : G.PhotonModes b) : ℝ :=
  ∏ i, (1+‖(p i:OSFourSpace)‖)^M

theorem joint_photon_bound {G b} (R : Routing G b) (m σ : ℝ) {r : ℝ} (hr : 0<r) (h1 : r≤1)
    (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ) (hδ : ∀ i ∈ E, 0≤δ i)
    (M : ℕ) (z : G.Modes b) :
    photonMoment (G := G) M z.1 * restrictedMass R m σ r E δ z ≤
      (∏ i ∈ E, δ i)*(exp 1*((M+2).factorial:ℝ)/r^(M+2))^G.photons * ‖R.term m σ (r/2) z‖ := by
  classical
  let x := fun i => ‖(z.1 i:OSFourSpace)‖
  let s := fun i => if i∈E then window (δ i) (z.1 i) else 1
  let d := fun i => if i∈E then δ i else 1
  let A := exp 1*((M+2).factorial:ℝ)/r^(M+2)
  have hD (i) : 0≤d i := by
    by_cases hi : i∈E
    · simpa [d,hi] using hδ i hi
    · simp [d,hi]
  have hS (i) : 0≤s i := by
    by_cases hi : i∈E
    · simpa [s,hi] using (window_bounds (hδ i hi) (z.1 i)).1
    · simp [s,hi]
  have hs (i) : s i ≤ d i*(1+x i)^2 := by
    have hx : 0≤x i := norm_nonneg _
    by_cases hi : i∈E
    · simp only [s,d,if_pos hi]
      exact (window_bounds (hδ i hi) _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx (by linarith) 2) (hδ i hi))
    · simp only [s,d,if_neg hi,one_mul]
      exact one_le_pow₀ (by linarith)
  have heach (i) : (1+x i)^M * exp (-(r*x i)) * s i ≤ d i*A := by
    have hx : 0≤x i := norm_nonneg _
    calc
      _ ≤ (1+x i)^M * exp (-(r*x i)) * (d i*(1+x i)^2) := mul_le_mul_of_nonneg_left (hs i) (by positivity)
      _ = d i*((1+x i)^(M+2)*exp (-(r*x i))) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_polynomial hr h1 hx _) (hD i)
  have hx0 (i) : 0≤1+x i := by dsimp [x]; positivity
  have hProd := Finset.prod_le_prod (s := Finset.univ) (fun i _ => mul_nonneg
    (mul_nonneg (pow_nonneg (hx0 i) _) (exp_pos _).le) (hS i))
    (fun i _ => heach i)
  have es : ∏ i, s i = ∏ i ∈ E, window (δ i) (z.1 i) := by simp [s,Finset.prod_ite_mem]
  have ed : ∏ i, d i = ∏ i ∈ E, δ i := by simp [d,Finset.prod_ite_mem]
  simp only [Finset.prod_mul_distrib,es,ed,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hProd
  rw [restrictedMass,graph_height_split R m σ r z,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (Finset.prod_nonneg (fun _ _ => (exp_pos _).le))]
  exact (show _ = ((∏ i, (1+x i)^M)*(∏ i, exp (-(r*x i)))*(∏ i ∈ E, window (δ i) (z.1 i)))*
    ‖R.term m σ (r/2) z‖ by unfold photonMoment; ring).le.trans (mul_le_mul_of_nonneg_right hProd (norm_nonneg _))

end UV.HeatLinkMarks

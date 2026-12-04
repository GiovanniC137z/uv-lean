import UV.ContinueOmegaResultContactTheta
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Algebra.Order.Floor.Semiring
import UV.ExpandedRadialOperatorHeatPreparation
import UV.ExpandedRadialOperatorBumpEnergy
import Lean.Util.CollectAxioms

/-! The literal torus product, matching logarithmic envelopes, and its
actual charged collar applications. The physical Fredholm determinant
and graph-source identifications remain separate statements. -/

/-! ## ExpandedTorusDeterminantEnvelope -/

/-!
The literal four-dimensional free heat-link determinant on an arbitrary
full reciprocal lattice. Its product and logarithm converge at every
positive width. The sharp logarithmic upper envelope is obtained by
choosing the concavity exponent `1 / (1 - log r)` inside the actual
Gaussian lattice sum. No determinant-envelope hypothesis is assumed.
-/

noncomputable section TorusDeterminantEnvelope

open Set Filter
open UV.ContinueNormalHolonomy
open scoped Topology

namespace UV.ExpandedTorusDeterminant

abbrev MomentumIndex := Fin 4 → ℤ
abbrev MomentumSpace := EuclideanSpace ℝ (Fin 4)

def integerSquare (n : MomentumIndex) : ℝ := ∑ i, (n i : ℝ)^2

theorem integerSquare_nonneg (n : MomentumIndex) : 0 ≤ integerSquare n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def integerVector (n : MomentumIndex) : MomentumSpace :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

theorem integerVector_norm_sq (n : MomentumIndex) :
    ‖integerVector n‖^2 = integerSquare n := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [integerVector, integerSquare, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

def heatLinkFactor (a q r : ℝ) : ℝ := 1+a*q*Real.exp (-(2*r*q))

def latticeVacuum (Q : MomentumIndex → ℝ) (a r : ℝ) : ℝ :=
  ∏' n, (heatLinkFactor a (Q n) r)^2

theorem heatLinkFactor_one_le {a q r : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    1 ≤ heatLinkFactor a q r := by
  unfold heatLinkFactor
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hq) (Real.exp_nonneg _))

theorem heatLink_log_nonneg {a q r : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    0 ≤ Real.log (heatLinkFactor a q r) :=
  Real.log_nonneg (heatLinkFactor_one_le ha hq)

theorem log_one_add_le_rpow_div {x p : ℝ} (hx : 0 ≤ x)
    (hp : 0 < p) (hp1 : p ≤ 1) : Real.log (1+x) ≤ x^p/p := by
  have hpos : 0 < 1+x := by positivity
  have hconc := Real.rpow_add_le_add_rpow zero_le_one hx hp.le hp1
  rw [Real.one_rpow] at hconc
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos p)
  rw [Real.log_rpow hpos p] at hlog
  apply (le_div_iff₀ hp).mpr
  nlinarith

theorem mul_exp_neg_le_inv {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) :
    q*Real.exp (-(r*q)) ≤ r⁻¹ := by
  have he := Real.pow_div_factorial_le_exp (r*q) (mul_nonneg hr.le hq) 1
  norm_num [Nat.factorial] at he
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-(r*q)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  apply (mul_le_mul_iff_right₀ hr).mp
  simpa only [mul_assoc, mul_inv_cancel₀ hr.ne'] using hm

theorem heatLink_excess_bound {a q r : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hr : 0 < r) :
    a*q*Real.exp (-(2*r*q)) ≤ (a/r)*Real.exp (-(r*q)) := by
  calc
    _ = a*(q*Real.exp (-(r*q)))*Real.exp (-(r*q)) := by
      rw [show -(2*r*q) = -(r*q)+ -(r*q) by ring, Real.exp_add]
      ring
    _ ≤ a*r⁻¹*Real.exp (-(r*q)) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv hq hr) ha) (Real.exp_nonneg _)
    _ = _ := by ring

theorem heatLink_log_linear_bound {a q r : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hr : 0 < r) :
    Real.log (heatLinkFactor a q r) ≤ (a/r)*Real.exp (-(r*q)) := by
  have hlog := Real.log_le_sub_one_of_pos
    (zero_lt_one.trans_le (heatLinkFactor_one_le (r := r) ha hq))
  have hbound := heatLink_excess_bound ha hq hr
  unfold heatLinkFactor at hlog ⊢
  linarith

/-- The variable concavity exponent keeps exactly the third power of
the logarithm after the four-dimensional Gaussian summation. -/
theorem heatLink_log_sharp_bound {a q r : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.log (heatLinkFactor a q r) ≤
      (max a 1*Real.exp 1)*(1-Real.log r)*
        Real.exp (-((r/(1-Real.log r))*q)) := by
  let L := 1-Real.log r
  let p := L⁻¹
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonpos hr.le hr1]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hp : 0 < p := inv_pos.mpr hL
  have hp1 : p ≤ 1 := (inv_le_one₀ hL).mpr hL1
  have hmax : 0 ≤ max a 1 := zero_le_one.trans (le_max_right _ _)
  have hap : a^p ≤ max a 1 := by
    by_cases ha1 : a ≤ 1
    · exact (Real.rpow_le_one ha ha1 hp.le).trans (le_max_right _ _)
    · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ha1) hp1
      rw [Real.rpow_one] at h
      exact h.trans (le_max_left _ _)
  have hrp : (r⁻¹)^p ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hr), Real.log_inv]
    apply Real.exp_le_exp.mpr
    change -Real.log r*L⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_iff₀ hL]
    dsimp only [L]
    linarith
  have hpow : (a*q*Real.exp (-(2*r*q)))^p ≤
      (max a 1*Real.exp 1)*Real.exp (-(r*p*q)) := by
    calc
      _ ≤ ((a/r)*Real.exp (-(r*q)))^p :=
        Real.rpow_le_rpow (by positivity) (heatLink_excess_bound ha hq hr) hp.le
      _ = (a^p*(r⁻¹)^p)*Real.exp (-(r*p*q)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (mul_nonneg ha (inv_nonneg.mpr hr.le))
          (Real.exp_nonneg _), Real.mul_rpow ha (inv_nonneg.mpr hr.le), ← Real.exp_mul]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hap hrp (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _) hmax)
        (Real.exp_nonneg _)
  have hlog := log_one_add_le_rpow_div
    (show 0 ≤ a*q*Real.exp (-(2*r*q)) by positivity) hp hp1
  change Real.log (heatLinkFactor a q r) ≤ _ at hlog
  calc
    _ ≤ (a*q*Real.exp (-(2*r*q)))^p/p := hlog
    _ ≤ ((max a 1*Real.exp 1)*Real.exp (-(r*p*q)))/p :=
      div_le_div_of_nonneg_right hpow hp.le
    _ = _ := by
      dsimp only [p]
      rw [show -(r*L⁻¹*q) = -((r/L)*q) by ring, div_inv_eq_mul]
      dsimp only [L]
      ring

theorem gaussian_four_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∑' n : MomentumIndex, Real.exp (-t*integerSquare n)) ≤
      (Real.pi^2*(normalTheta 1 0)^4)/t^2 := by
  have hsum : (∑' n : MomentumIndex, Real.exp (-t*integerSquare n)) = (normalTheta t 0)^4 := (contact_gaussian_sum ht).2
  rw [hsum]
  obtain ⟨hl, hu⟩ := contact_theta_small ht ht1
  have hpow := pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans hl) hu 4
  have hsqrt : (Real.sqrt (Real.pi/t))^4 = (Real.pi/t)^2 := by
    rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, hsqrt] at hpow
  exact hpow.trans_eq (by ring)

theorem lattice_log_summable (Q : MomentumIndex → ℝ) {a s r : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) :
    Summable (fun n => Real.log (heatLinkFactor a (Q n) r)) := by
  have hQ0 n : 0 ≤ Q n := (mul_nonneg hs.le (integerSquare_nonneg n)).trans (hQ n)
  have hg : Summable (fun n : MomentumIndex =>
      (a/r)*Real.exp (-(r*s)*integerSquare n)) :=
    (contact_gaussian_sum (mul_pos hr hs)).1.mul_left (a/r)
  apply Summable.of_nonneg_of_le (fun n => heatLink_log_nonneg ha (hQ0 n)) _ hg
  intro n
  apply (heatLink_log_linear_bound ha (hQ0 n) hr).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg ha hr.le)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (hQ n) hr.le]

theorem latticeVacuum_hasProd_exp (Q : MomentumIndex → ℝ) {a s r : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) :
    HasProd (fun n => (heatLinkFactor a (Q n) r)^2)
      (Real.exp (2*∑' n, Real.log (heatLinkFactor a (Q n) r))) := by
  have hlog := lattice_log_summable Q ha hs hr hQ
  have hp := (hlog.hasSum.mul_left 2).rexp
  have he (n : MomentumIndex) :
      Real.exp (2*Real.log (heatLinkFactor a (Q n) r)) = (heatLinkFactor a (Q n) r)^2 := by
    have hQ0 : 0 ≤ Q n := (mul_nonneg hs.le (integerSquare_nonneg n)).trans (hQ n)
    simpa only [Nat.cast_ofNat, Real.exp_log (zero_lt_one.trans_le (heatLinkFactor_one_le ha hQ0))] using Real.exp_nat_mul (Real.log (heatLinkFactor a (Q n) r)) 2
  exact hp.congr_fun fun n => (he n).symm

theorem latticeVacuum_eq_exp (Q : MomentumIndex → ℝ) {a s r : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) :
    latticeVacuum Q a r = Real.exp (2*∑' n, Real.log (heatLinkFactor a (Q n) r)) :=
  (latticeVacuum_hasProd_exp Q ha hs hr hQ).tprod_eq

theorem latticeVacuum_pos (Q : MomentumIndex → ℝ) {a s r : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) : 0 < latticeVacuum Q a r := by
  rw [latticeVacuum_eq_exp Q ha hs hr hQ]
  exact Real.exp_pos _

theorem latticeVacuum_log (Q : MomentumIndex → ℝ) {a s r : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) :
    Real.log (latticeVacuum Q a r) = 2*∑' n, Real.log (heatLinkFactor a (Q n) r) := by
  rw [latticeVacuum_eq_exp Q ha hs hr hQ, Real.log_exp]

theorem heatLink_log_continuous {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    Continuous (fun r => Real.log (heatLinkFactor a q r)) := by
  apply Continuous.log
  · unfold heatLinkFactor
    fun_prop
  · intro r
    exact (zero_lt_one.trans_le (heatLinkFactor_one_le (r := r) ha hq)).ne'

theorem latticeLog_continuousAt (Q : MomentumIndex → ℝ) {a s r : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) :
    ContinuousAt (fun u => ∑' n, Real.log (heatLinkFactor a (Q n) u)) r := by
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hQ0 n : 0 ≤ Q n := (mul_nonneg hs.le (integerSquare_nonneg n)).trans (hQ n)
  have hsum : Summable (fun n : MomentumIndex =>
      (a/δ)*Real.exp (-(δ*s)*integerSquare n)) :=
    (contact_gaussian_sum (mul_pos hδ hs)).1.mul_left (a/δ)
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro n
    exact (heatLink_log_continuous ha (hQ0 n)).continuousAt.tendsto
  · filter_upwards [eventually_ge_nhds (show δ < r by dsimp only [δ]; linarith)] with u hu
    intro n
    have hu0 : 0 < u := hδ.trans_le hu
    rw [Real.norm_of_nonneg (heatLink_log_nonneg ha (hQ0 n))]
    calc
      _ ≤ (a/u)*Real.exp (-(u*Q n)) := heatLink_log_linear_bound ha (hQ0 n) hu0
      _ ≤ (a/δ)*Real.exp (-(δ*Q n)) := mul_le_mul
        (div_le_div_of_nonneg_left ha hδ hu)
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hu (hQ0 n))))
        (Real.exp_nonneg _) (div_nonneg ha hδ.le)
      _ ≤ (a/δ)*Real.exp (-(δ*s)*integerSquare n) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg ha hδ.le)
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ -(δ*(s*integerSquare n)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left (hQ n) hδ.le)
          _ = _ := by ring

theorem latticeVacuum_continuousOn (Q : MomentumIndex → ℝ) {a s : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) :
    ContinuousOn (latticeVacuum Q a) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn
      (fun r => Real.exp (2*∑' n, Real.log (heatLinkFactor a (Q n) r))) (Ioi (0 : ℝ)) := by
    intro r hr
    have hpoint : ContinuousAt
        (fun u => Real.exp (2*∑' n, Real.log (heatLinkFactor a (Q n) u))) r :=
      (continuousAt_const.mul (latticeLog_continuousAt Q ha hs hr hQ)).rexp
    exact hpoint.continuousWithinAt
  exact hcont.congr (fun r hr => latticeVacuum_eq_exp Q ha hs hr hQ)

/-- An actual product estimate for every coercive four-dimensional
momentum quadratic form. The next theorem supplies that coercivity for
an arbitrary reciprocal-lattice linear equivalence. -/
theorem latticeVacuum_log_upper (Q : MomentumIndex → ℝ) {a s : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (hs1 : s ≤ 1)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      Real.log (latticeVacuum Q a r) ≤ C/r^2*(1-Real.log r)^3 := by
  let K := Real.pi^2*(normalTheta 1 0)^4
  let C := 2*(max a 1*Real.exp 1)*K/s^2+1
  have hK : 0 ≤ K := by positivity
  have ha1 : 0 < max a 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r hr
  let L := 1-Real.log r
  let t := s*r/L
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonpos hr.1.le hr.2]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have ht : 0 < t := div_pos (mul_pos hs hr.1) hL
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hL).mpr
    rw [one_mul]
    exact (mul_le_one₀ hs1 hr.1.le hr.2).trans hL1
  have hQ0 n : 0 ≤ Q n := (mul_nonneg hs.le (integerSquare_nonneg n)).trans (hQ n)
  have hb (n : MomentumIndex) : Real.log (heatLinkFactor a (Q n) r) ≤
      ((max a 1*Real.exp 1)*L)*Real.exp (-t*integerSquare n) := by
    apply (heatLink_log_sharp_bound ha (hQ0 n) hr.1 hr.2).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hQ n) (div_nonneg hr.1.le hL.le)
    calc
      _ ≤ -((r/L)*(s*integerSquare n)) := neg_le_neg h
      _ = _ := by dsimp only [t]; ring
  have hsum := (lattice_log_summable Q ha hs hr.1 hQ).tsum_le_tsum hb
    ((contact_gaussian_sum ht).1.mul_left ((max a 1*Real.exp 1)*L))
  rw [tsum_mul_left] at hsum
  have hgauss := gaussian_four_bound ht ht1
  change (∑' n, Real.exp (-t*integerSquare n)) ≤ K/t^2 at hgauss
  rw [latticeVacuum_log Q ha hs hr.1 hQ]
  calc
    _ ≤ 2*(((max a 1*Real.exp 1)*L)*(K/t^2)) :=
      mul_le_mul_of_nonneg_left (hsum.trans
        (mul_le_mul_of_nonneg_left hgauss (by positivity))) (by norm_num)
    _ = (2*(max a 1*Real.exp 1)*K/s^2)/r^2*L^3 := by
      dsimp only [t]
      field_simp [hs.ne', hr.1.ne', hL.ne']
    _ ≤ C/r^2*L^3 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL.le 3)
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      dsimp only [C]
      linarith

def latticeSquare (B : MomentumSpace ≃L[ℝ] MomentumSpace) (n : MomentumIndex) : ℝ :=
  ‖B (integerVector n)‖^2

theorem latticeSquare_coercive (B : MomentumSpace ≃L[ℝ] MomentumSpace) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ n, s*integerSquare n ≤ κ*latticeSquare B n := by
  let M := max ‖B.symm.toContinuousLinearMap‖ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let s := min (κ/M^2) 1
  have hs : 0 < s := lt_min (div_pos hκ (sq_pos_of_pos hM)) zero_lt_one
  refine ⟨s, hs, min_le_right _ _, ?_⟩
  intro n
  have hnorm : ‖integerVector n‖ ≤ M*‖B (integerVector n)‖ := by
    calc
      _ = ‖B.symm (B (integerVector n))‖ := by rw [B.symm_apply_apply]
      _ ≤ ‖B.symm.toContinuousLinearMap‖*‖B (integerVector n)‖ :=
        B.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [integerVector_norm_sq, mul_pow] at hsquare
  have hratio : (κ/M^2)*integerSquare n ≤ κ*latticeSquare B n := by
    apply (mul_le_mul_of_nonneg_left hsquare (div_nonneg hκ.le (sq_nonneg M))).trans_eq
    unfold latticeSquare
    field_simp [hM.ne']
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (integerSquare_nonneg n)).trans hratio

/-- The manuscript's literal free factor, with `σ² = κ r` and the
reciprocal lattice parameterized by a real linear equivalence. -/
def torusVacuum (B : MomentumSpace ≃L[ℝ] MomentumSpace) (m κ r : ℝ) : ℝ :=
  ∏' n : MomentumIndex,
    (1+(m^2)⁻¹*latticeSquare B n*Real.exp (-(2*κ*r*latticeSquare B n)))^2

theorem torusVacuum_eq_latticeVacuum (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hκ : 0 < κ) (r : ℝ) :
    torusVacuum B m κ r =
      latticeVacuum (fun n => κ*latticeSquare B n) ((m^2)⁻¹/κ) r := by
  unfold torusVacuum latticeVacuum
  apply tprod_congr
  intro n
  unfold heatLinkFactor
  rw [show -(2*r*(κ*latticeSquare B n)) = -(2*κ*r*latticeSquare B n) by ring,
    show ((m^2)⁻¹/κ)*(κ*latticeSquare B n) = (m^2)⁻¹*latticeSquare B n by
      field_simp [hκ.ne']]

theorem torusVacuum_positive (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) : 0 < torusVacuum B m κ r := by
  obtain ⟨s, hs, _, hQ⟩ := latticeSquare_coercive B hκ
  rw [torusVacuum_eq_latticeVacuum B hκ r]
  exact latticeVacuum_pos _ (div_nonneg (inv_nonneg.mpr (sq_nonneg m)) hκ.le) hs hr hQ

theorem torusVacuum_hasProd (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    HasProd (fun n : MomentumIndex =>
      (1+(m^2)⁻¹*latticeSquare B n*Real.exp (-(2*κ*r*latticeSquare B n)))^2)
        (torusVacuum B m κ r) := by
  obtain ⟨s, hs, _, hQ⟩ := latticeSquare_coercive B hκ
  have h : HasProd (fun n =>
      (heatLinkFactor ((m^2)⁻¹/κ) (κ*latticeSquare B n) r)^2)
      (latticeVacuum (fun n => κ*latticeSquare B n) ((m^2)⁻¹/κ) r) :=
    (latticeVacuum_hasProd_exp (fun n => κ*latticeSquare B n)
      (div_nonneg (inv_nonneg.mpr (sq_nonneg m)) hκ.le) hs hr hQ).multipliable.hasProd
  rw [← torusVacuum_eq_latticeVacuum B hκ r] at h
  apply h.congr_fun
  intro n
  unfold heatLinkFactor
  rw [show -(2*r*(κ*latticeSquare B n)) = -(2*κ*r*latticeSquare B n) by ring,
    show ((m^2)⁻¹/κ)*(κ*latticeSquare B n) = (m^2)⁻¹*latticeSquare B n by
      field_simp [hκ.ne']]

theorem torusVacuum_logSeries_summable (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    Summable (fun n : MomentumIndex =>
      Real.log (1+(m^2)⁻¹*latticeSquare B n*Real.exp (-(2*κ*r*latticeSquare B n)))) := by
  obtain ⟨s, hs, _, hQ⟩ := latticeSquare_coercive B hκ
  have h := lattice_log_summable (fun n => κ*latticeSquare B n)
    (div_nonneg (inv_nonneg.mpr (sq_nonneg m)) hκ.le) hs hr hQ
  apply h.congr
  intro n
  unfold heatLinkFactor
  rw [show -(2*r*(κ*latticeSquare B n)) = -(2*κ*r*latticeSquare B n) by ring,
    show ((m^2)⁻¹/κ)*(κ*latticeSquare B n) = (m^2)⁻¹*latticeSquare B n by
      field_simp [hκ.ne']]

theorem torusVacuum_continuousOn (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn (torusVacuum B m κ) (Ioi (0 : ℝ)) := by
  obtain ⟨s, hs, _, hQ⟩ := latticeSquare_coercive B hκ
  have h := latticeVacuum_continuousOn (fun n => κ*latticeSquare B n)
    (div_nonneg (inv_nonneg.mpr (sq_nonneg m)) hκ.le) hs hQ
  exact h.congr (fun r _ => torusVacuum_eq_latticeVacuum B hκ r)

/-- The actual torus determinant has the required `r⁻² log³(1/r)`
upper envelope on every full reciprocal lattice. -/
theorem torusVacuum_log_upper (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      Real.log (torusVacuum B m κ r) ≤ C/r^2*(1-Real.log r)^3 := by
  obtain ⟨s, hs, hs1, hQ⟩ := latticeSquare_coercive B hκ
  obtain ⟨C, hC, hbound⟩ := latticeVacuum_log_upper (fun n => κ*latticeSquare B n)
    (div_nonneg (inv_nonneg.mpr (sq_nonneg m)) hκ.le) hs hs1 hQ
  refine ⟨C, hC, ?_⟩
  intro r hr
  rw [torusVacuum_eq_latticeVacuum B hκ r]
  exact hbound r hr

end UV.ExpandedTorusDeterminant

end TorusDeterminantEnvelope

/-! ## ExpandedTorusDeterminantLower -/

/-!
A matching lower envelope for the literal free torus product. A finite
four-dimensional box of lattice points has radius of order
`sqrt ((1 - log r) / r)`. Each logarithmic factor on that box is bounded
below by a fixed positive fraction of `1 - log r`.
-/

noncomputable section TorusDeterminantLower

open Set
open scoped BigOperators

namespace UV.ExpandedTorusDeterminant

def latticeBox (N : ℕ) (p : Fin 4 → Fin N) : MomentumIndex :=
  fun i => (N : ℤ)+(p i : ℕ)

theorem latticeBox_injective (N : ℕ) : Function.Injective (latticeBox N) := by
  intro p q hpq
  funext i
  apply Fin.ext
  have h := congrFun hpq i
  change (N : ℤ)+(p i : ℕ) = (N : ℤ)+(q i : ℕ) at h
  exact_mod_cast add_left_cancel h

theorem latticeBox_square_bounds (N : ℕ) (p : Fin 4 → Fin N) :
    4*(N : ℝ)^2 ≤ integerSquare (latticeBox N p) ∧
      integerSquare (latticeBox N p) ≤ 16*(N : ℝ)^2 := by
  have hcoord0 (i : Fin 4) : (N : ℝ) ≤ (latticeBox N p i : ℝ) := by
    dsimp only [latticeBox]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (p i : ℕ)]
  have hcoord1 (i : Fin 4) : (latticeBox N p i : ℝ) ≤ 2*(N : ℝ) := by
    have hp : (p i : ℝ) < (N : ℝ) := by exact_mod_cast (p i).isLt
    dsimp only [latticeBox]
    push_cast
    linarith
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg N) (hcoord0 i) 2)
    simpa only [integerSquare, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using h
  · calc
      _ ≤ ∑ _i : Fin 4, (2*(N : ℝ))^2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ ((Nat.cast_nonneg N).trans (hcoord0 i)) (hcoord1 i) 2)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem latticeVacuum_log_box_lower (Q : MomentumIndex → ℝ) {a α r W : ℝ}
    (ha : 0 ≤ a) (hα : 0 < α) (hr : 0 < r)
    (hQ : ∀ n, α*integerSquare n ≤ Q n) (N : ℕ)
    (hterm : ∀ p : Fin 4 → Fin N, W ≤ Real.log (heatLinkFactor a (Q (latticeBox N p)) r)) :
    2*(N : ℝ)^4*W ≤ Real.log (latticeVacuum Q a r) := by
  classical
  let S : Finset MomentumIndex := Finset.univ.image (latticeBox N)
  have hcard : S.card = N^4 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (latticeBox_injective N), Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hsum : (N : ℝ)^4*W ≤ ∑ n ∈ S, Real.log (heatLinkFactor a (Q n) r) := by
    have h := Finset.sum_le_sum (s := S) (f := fun _ => W)
      (g := fun n => Real.log (heatLinkFactor a (Q n) r)) (fun n hn => by
        obtain ⟨p, _hp, rfl⟩ := Finset.mem_image.mp hn
        exact hterm p)
    simpa only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow] using h
  have hlog := lattice_log_summable Q ha hα hr hQ
  have hQ0 n : 0 ≤ Q n := (mul_nonneg hα.le (integerSquare_nonneg n)).trans (hQ n)
  have htotal := hlog.sum_le_tsum S (fun n _ => heatLink_log_nonneg ha (hQ0 n))
  rw [latticeVacuum_log Q ha hα hr hQ]
  calc
    _ = 2*((N : ℝ)^4*W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.trans htotal) (by norm_num)

/-- Coercivity and an upper quadratic bound are derived from the actual
lattice below. They control the size of a concrete finite box, rather
than assuming the desired logarithmic lower envelope. -/
theorem latticeVacuum_log_lower (Q : MomentumIndex → ℝ) {a α β : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hQlo : ∀ n, α*integerSquare n ≤ Q n)
    (hQhi : ∀ n, Q n ≤ β*integerSquare n) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∀ r ∈ Ioc (0 : ℝ) δ,
      c/r^2*(1-Real.log r)^3 ≤ Real.log (latticeVacuum Q a r) := by
  let γ := a*α/(64*β)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let D := 256*β+4*(1+|Real.log γ|)+1
  have hD : 0 < D := by dsimp only [D]; positivity
  let δ := Real.exp (-D)
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD.le)
  let c := (131072*β^2)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨δ, c, hδ, hδ1, hc, ?_⟩
  intro r hr
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2.trans hδ1
  let L := 1-Real.log r
  have hlogr : Real.log r ≤ -D := by
    have h := Real.log_le_log hr.1 hr.2
    simpa only [δ, Real.log_exp] using h
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonpos hr.1.le hr1]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLβ : 256*β ≤ L := by
    dsimp only [L, D] at hlogr ⊢
    linarith [abs_nonneg (Real.log γ)]
  have hLγ : 4*(1+|Real.log γ|) ≤ L := by
    dsimp only [L, D] at hlogr ⊢
    linarith
  let R := Real.sqrt (L/(64*β*r))
  have hden : 0 < 64*β*r := by positivity
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = L/(64*β*r) := Real.sq_sqrt (div_nonneg hL.le hden.le)
  have hRbig : 2 ≤ R := by
    have hratio : 4 ≤ L/(64*β*r) := by
      apply (le_div_iff₀ hden).mpr
      have h := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 256*β by positivity)
      nlinarith only [h, hLβ]
    nlinarith only [hR2, hratio, hR0]
  let N := Nat.floor R
  have hNlo : R/2 ≤ (N : ℝ) := by
    have h := Nat.lt_floor_add_one R
    change R < (N : ℝ)+1 at h
    linarith
  have hNhi : (N : ℝ) ≤ R := Nat.floor_le hR0
  have hNlo2 : R^2/4 ≤ (N : ℝ)^2 := by
    have h := pow_le_pow_left₀ (div_nonneg hR0 (by norm_num)) hNlo 2
    nlinarith only [h]
  have hNhi2 : (N : ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNhi 2
  have hterm (p : Fin 4 → Fin N) :
      L/4 ≤ Real.log (heatLinkFactor a (Q (latticeBox N p)) r) := by
    let q := Q (latticeBox N p)
    have hqlo : α*R^2 ≤ q := by
      have h1 := mul_le_mul_of_nonneg_left (latticeBox_square_bounds N p).1 hα.le
      have h2 := mul_le_mul_of_nonneg_left hNlo2 hα.le
      have h3 := hQlo (latticeBox N p)
      change α*integerSquare (latticeBox N p) ≤ q at h3
      nlinarith only [h1, h2, h3]
    have hqhi : q ≤ 16*β*R^2 := by
      have h1 := mul_le_mul_of_nonneg_left (latticeBox_square_bounds N p).2 hβ.le
      have h2 := mul_le_mul_of_nonneg_left hNhi2 hβ.le
      have h3 := hQhi (latticeBox N p)
      change q ≤ β*integerSquare (latticeBox N p) at h3
      nlinarith only [h1, h2, h3]
    have hq : 0 < q := (mul_pos hα (sq_pos_of_pos (by linarith : 0 < R))).trans_le hqlo
    have haql : γ*L/r ≤ a*q := by
      calc
        _ = a*(α*R^2) := by
          rw [hR2]
          dsimp only [γ]
          field_simp [hβ.ne', hr.1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hqlo ha.le
    have htime : 2*r*q ≤ L/2 := by
      calc
        _ ≤ 2*r*(16*β*R^2) := mul_le_mul_of_nonneg_left hqhi (by positivity)
        _ = _ := by rw [hR2]; field_simp [hβ.ne', hr.1.ne']; norm_num
    have hlogaq : L-1+Real.log γ ≤ Real.log (a*q) := by
      have h := Real.log_le_log (div_pos (mul_pos hγ hL) hr.1) haql
      rw [Real.log_div (mul_ne_zero hγ.ne' hL.ne') hr.1.ne',
        Real.log_mul hγ.ne' hL.ne'] at h
      have hlogL := Real.log_nonneg hL1
      dsimp only [L]
      linarith only [h, hlogL]
    have hx : 0 < a*q*Real.exp (-(2*r*q)) := by positivity
    have hlogx : L/4 ≤ Real.log (a*q*Real.exp (-(2*r*q))) := by
      rw [Real.log_mul (mul_pos ha hq).ne' (Real.exp_ne_zero _), Real.log_exp]
      nlinarith only [hlogaq, htime, hLγ, neg_le_abs (Real.log γ)]
    exact hlogx.trans (Real.log_le_log hx (by unfold heatLinkFactor; linarith))
  have hbox := latticeVacuum_log_box_lower Q ha.le hα hr.1 hQlo N hterm
  have hN4 := pow_le_pow_left₀ (div_nonneg hR0 (by norm_num)) hNlo 4
  apply le_trans _ hbox
  calc
    _ = 2*(R/2)^4*(L/4) := by
      rw [div_pow, show R^4 = (R^2)^2 by ring, hR2]
      dsimp only [c, L]
      field_simp [hβ.ne', hr.1.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN4 (by norm_num)) (div_nonneg hL.le (by norm_num))

theorem latticeSquare_upper (B : MomentumSpace ≃L[ℝ] MomentumSpace) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ β : ℝ, 0 < β ∧ ∀ n, κ*latticeSquare B n ≤ β*integerSquare n := by
  let β := max (κ*‖B.toContinuousLinearMap‖^2) 1
  refine ⟨β, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro n
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (B.toContinuousLinearMap.le_opNorm (integerVector n)) 2
  rw [mul_pow, integerVector_norm_sq] at h
  calc
    _ ≤ κ*(‖B.toContinuousLinearMap‖^2*integerSquare n) :=
      mul_le_mul_of_nonneg_left h hκ.le
    _ = (κ*‖B.toContinuousLinearMap‖^2)*integerSquare n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (integerSquare_nonneg n)

theorem torusVacuum_log_lower (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∀ r ∈ Ioc (0 : ℝ) δ,
      c/r^2*(1-Real.log r)^3 ≤ Real.log (torusVacuum B m κ r) := by
  obtain ⟨α, hα, _, hQlo⟩ := latticeSquare_coercive B hκ
  obtain ⟨β, hβ, hQhi⟩ := latticeSquare_upper B hκ
  have ha : 0 < (m^2)⁻¹/κ := div_pos (inv_pos.mpr (sq_pos_of_pos hm)) hκ
  obtain ⟨δ, c, hδ, hδ1, hc, hbound⟩ :=
    latticeVacuum_log_lower (fun n => κ*latticeSquare B n) ha hα hβ hQlo hQhi
  refine ⟨δ, c, hδ, hδ1, hc, ?_⟩
  intro r hr
  rw [torusVacuum_eq_latticeVacuum B hκ r]
  exact hbound r hr

/-- Matching small-radius envelopes for the actual explicit product on
any full four-dimensional reciprocal lattice. Identification with an
independently constructed Fredholm determinant is a separate bridge. -/
theorem torusVacuum_log_two_sided (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    ∃ δ c C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ r ∈ Ioc (0 : ℝ) δ,
        c/r^2*(1-Real.log r)^3 ≤ Real.log (torusVacuum B m κ r) ∧
          Real.log (torusVacuum B m κ r) ≤ C/r^2*(1-Real.log r)^3 := by
  obtain ⟨δ, c, hδ, hδ1, hc, hl⟩ := torusVacuum_log_lower B hm hκ
  obtain ⟨C, hC, hu⟩ := torusVacuum_log_upper (m := m) B hκ
  exact ⟨δ, c, C, hδ, hδ1, hc, hC, fun r hr =>
    ⟨hl r hr, hu r ⟨hr.1, hr.2.trans hδ1⟩⟩⟩

/-- A single fixed nonzero lattice mode gives a uniform positive
logarithmic contribution throughout the unit collar. -/
theorem latticeVacuum_log_uniform_positive (Q : MomentumIndex → ℝ) {a s : ℝ}
    (ha : 0 < a) (hs : 0 < s)
    (hQ : ∀ n, s*integerSquare n ≤ Q n) :
    ∃ k : ℝ, 0 < k ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      k ≤ Real.log (latticeVacuum Q a r) := by
  let n₀ : MomentumIndex := fun _ => 1
  let q := Q n₀
  have hq : 0 < q := by
    have h := hQ n₀
    have hn : integerSquare n₀ = 4 := by norm_num [integerSquare, n₀]
    rw [hn] at h
    dsimp only [q]
    nlinarith only [hs, h]
  let k := 2*Real.log (heatLinkFactor a q 1)
  have hk : 0 < k := by
    apply mul_pos (by norm_num) (Real.log_pos _)
    unfold heatLinkFactor
    have h := mul_pos (mul_pos ha hq) (Real.exp_pos (-(2*1*q)))
    linarith only [h]
  refine ⟨k, hk, ?_⟩
  intro r hr
  have hfac : heatLinkFactor a q 1 ≤ heatLinkFactor a q r := by
    unfold heatLinkFactor
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le hq.le)
    apply Real.exp_le_exp.mpr
    nlinarith only [hr.2, hq]
  have hlog : Real.log (heatLinkFactor a q 1) ≤
      Real.log (heatLinkFactor a q r) :=
    Real.log_le_log (zero_lt_one.trans_le (heatLinkFactor_one_le ha.le hq.le)) hfac
  have hsum := (lattice_log_summable Q ha.le hs hr.1 hQ).le_tsum n₀
    (fun n _ => heatLink_log_nonneg ha.le
      ((mul_nonneg hs.le (integerSquare_nonneg n)).trans (hQ n)))
  rw [latticeVacuum_log Q ha.le hs hr.1 hQ]
  exact mul_le_mul_of_nonneg_left (hlog.trans hsum) (by norm_num)

/-- The explicit small-radius lower envelope extends to every positive
radius in the unit collar. Only a fixed positive mode contribution is
needed away from the singular endpoint. -/
theorem torusVacuum_log_lower_global (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    ∃ a : ℝ, 0 < a ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      a/r^2*(1-Real.log r)^3 ≤ Real.log (torusVacuum B m κ r) := by
  obtain ⟨δ, c, hδ, hδ1, hc, hsmall⟩ := torusVacuum_log_lower B hm hκ
  obtain ⟨s, hs, _, hQ⟩ := latticeSquare_coercive B hκ
  obtain ⟨k, hk, hlarge⟩ := latticeVacuum_log_uniform_positive
    (fun n => κ*latticeSquare B n)
    (div_pos (inv_pos.mpr (sq_pos_of_pos hm)) hκ) hs hQ
  let L := 1-Real.log δ
  have hL : 0 < L := by
    dsimp only [L]
    linarith [Real.log_nonpos hδ.le hδ1]
  let a := min c (k*δ^2/L^3)
  have ha : 0 < a := lt_min hc (div_pos (mul_pos hk (sq_pos_of_pos hδ)) (pow_pos hL 3))
  refine ⟨a, ha, ?_⟩
  intro r hr
  by_cases hrδ : r ≤ δ
  · apply le_trans _ (hsmall r ⟨hr.1, hrδ⟩)
    apply mul_le_mul_of_nonneg_right _
      (pow_nonneg (by linarith [Real.log_nonpos hr.1.le hr.2]) 3)
    exact div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg r)
  · have hδr : δ ≤ r := (lt_of_not_ge hrδ).le
    have hLr : 1-Real.log r ≤ L := by
      have h := Real.log_le_log hδ hδr
      dsimp only [L]
      linarith only [h]
    have hrad : δ^2 ≤ r^2 := pow_le_pow_left₀ hδ.le hδr 2
    have hlarge' : k ≤ Real.log (torusVacuum B m κ r) := by
      rw [torusVacuum_eq_latticeVacuum B hκ r]
      exact hlarge r hr
    apply le_trans _ hlarge'
    calc
      _ ≤ a/r^2*L^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [Real.log_nonpos hr.1.le hr.2]) hLr 3)
        (div_nonneg ha.le (sq_nonneg r))
      _ ≤ a/δ^2*L^3 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left ha.le (sq_pos_of_pos hδ) hrad) (pow_nonneg hL.le 3)
      _ ≤ (k*δ^2/L^3)/δ^2*L^3 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg δ)) (pow_nonneg hL.le 3)
      _ = k := by field_simp [hδ.ne', hL.ne']

theorem torusVacuum_exp_lower (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    ∃ a : ℝ, 0 < a ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      Real.exp (a/r^2*UV.ResumeCollarSpectral.durationLog r^3) ≤ torusVacuum B m κ r := by
  obtain ⟨a, ha, hbound⟩ := torusVacuum_log_lower_global B hm hκ
  refine ⟨a, ha, ?_⟩
  intro r hr
  calc
    _ = Real.exp (a/r^2*(1-Real.log r)^3) := by
      rw [UV.ResumeCollarSpectral.durationLog, abs_of_nonpos (Real.log_nonpos hr.1.le hr.2)]
      congr 1
    _ ≤ Real.exp (Real.log (torusVacuum B m κ r)) := Real.exp_le_exp.mpr (hbound r hr)
    _ = _ := Real.exp_log (torusVacuum_positive B hκ hr.1)

end UV.ExpandedTorusDeterminant

end TorusDeterminantLower

/-! Actual collar consequences for the literal lattice product. These
statements derive the spatial envelope from the product itself. They
do not identify an independently constructed physical Fredholm
determinant or a graph source with this product. -/

noncomputable section TorusCollarApplications

open Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure collarHSSq weightedCollarMultiplier)
open scoped ENNReal Topology InnerProductSpace

namespace UV.ExpandedTorusDeterminant

def torusWeight (B : MomentumSpace ≃L[ℝ] MomentumSpace) (m κ N r : ℝ) : ℝ :=
  r ^ (-N) * torusVacuum B m κ r

theorem torusWeight_positive (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ N r : ℝ} (hκ : 0 < κ) (hr : 0 < r) : 0 < torusWeight B m κ N r :=
  mul_pos (Real.rpow_pos_of_pos hr _) (torusVacuum_positive B hκ hr)

theorem torusWeight_continuousOn (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hκ : 0 < κ) (N : ℝ) :
    ContinuousOn (torusWeight B m κ N) (Ioi (0 : ℝ)) := by
  have hp : ContinuousOn (fun r : ℝ => r ^ (-N)) (Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt hr))
  exact hp.mul (torusVacuum_continuousOn (m := m) B hκ)

theorem torusWeight_aestronglyMeasurable (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    (m N : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    AEStronglyMeasurable (torusWeight B m κ N) radialMeasure := by
  change AEStronglyMeasurable (torusWeight B m κ N)
    ((volume : Measure ℝ).restrict (Ioc 0 1))
  have hcont : ContinuousOn (torusWeight B m κ N) (Ioc (0 : ℝ) 1) :=
    (torusWeight_continuousOn (m := m) B hκ N).mono Ioc_subset_Ioi_self
  exact hcont.aestronglyMeasurable measurableSet_Ioc

theorem torusWeight_log_growth (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ : ℝ} (hκ : 0 < κ) (N : ℝ) :
    ∃ A > 0, ∀ r ∈ Ioc (0 : ℝ) 1,
      torusWeight B m κ N r ≤ Real.exp (logWeight A r) := by
  obtain ⟨C, hC, hbound⟩ := torusVacuum_log_upper (m := m) B hκ
  have hsource (r : ℝ) (hr : r ∈ Ioc 0 1) :
      Real.log (torusVacuum B m κ r) ≤
        C*(1+(1+|Real.log r|)^3/r^2) := by
    calc
      _ ≤ C/r^2*(1-Real.log r)^3 := hbound r hr
      _ ≤ C + C/r^2*(1-Real.log r)^3 := le_add_of_nonneg_left hC.le
      _ = _ := by
        rw [abs_of_nonpos (Real.log_nonpos hr.1.le hr.2)]
        ring
  exact UV.ExpandedCollarEnvelope.source_envelope_implies_heat_weight C N
    (torusWeight B m κ N)
    (UV.ExpandedCollarEnvelope.weighted_determinant_envelope
      (torusVacuum B m κ) C N (fun r hr => torusVacuum_positive B hκ hr.1) hsource)

theorem torusWeight_exp_lower (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ N : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hN : 0 ≤ N) :
    ∃ a : ℝ, 0 < a ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      Real.exp (a/r^2*UV.ResumeCollarSpectral.durationLog r^3) ≤ torusWeight B m κ N r := by
  obtain ⟨a, ha, hbound⟩ := torusVacuum_exp_lower B hm hκ
  refine ⟨a, ha, ?_⟩
  intro r hr
  apply (hbound r hr).trans
  have hp : 1 ≤ r^(-N) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (neg_nonpos.mpr hN)
  exact le_mul_of_one_le_left (torusVacuum_positive B hκ hr.1).le hp

/-- Fixed-time bare collar and every bounded positive input, for the
actual literal torus product. No determinant growth bound is a premise. -/
theorem exists_torus_bare_collar {ι : Type*} {c m κ t : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hc : 0 < c) (hκ : 0 < κ) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (N : ℝ) :
    ∃ A : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ x, ∀ᵐ r ∂radialMeasure, A x r =
        (Real.sqrt (torusWeight B m κ N r) : ℂ)*complexRadialHeat hc b e he t x r) ∧
      Summable (fun i => ‖A (complexRadialBasis b i)‖^2) ∧
      Function.Injective A ∧
      ∀ D : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
        D.IsPositive → D ≠ 0 →
          0 < preparedRadialTrace (complexRadialBasis b) A D ∧
          preparedRadialTrace (complexRadialBasis b) A D ≠ ⊤ := by
  obtain ⟨C, hC, hbound⟩ := torusWeight_log_growth (m := m) B hκ N
  let F := torusWeight B m κ N
  let M : ℝ → ℂ := fun r => Real.sqrt (F r)
  have hF : AEStronglyMeasurable F radialMeasure :=
    torusWeight_aestronglyMeasurable B m N hκ
  have hFpos (r : ℝ) (hr : r ∈ Ioc 0 1) : 0 < F r :=
    torusWeight_positive B hκ hr.1
  have hM : AEStronglyMeasurable M radialMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hF)
  have hMb (r : ℝ) (hr : r ∈ Ioc 0 1) : ‖M r‖^2 ≤ Real.exp (logWeight C r) := by
    dsimp only [M]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hFpos r hr).le]
    exact hbound r hr
  obtain ⟨A, hA, hAs, _hNorm, _hHS⟩ :=
    exists_log_growth_weighted_complexRadialHeat hc hC ht b e he M hM hMb
  have hAI : Function.Injective A := by
    apply weighted_heat_injective hc b e he t M _ A hA
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hFpos r hr)).ne'
  refine ⟨A, hA, hAs, hAI, ?_⟩
  intro D hD hDn
  have h := preparedRadialTrace_pos_le (complexRadialBasis b) A D hAs hAI hD hDn
  have hfinite : (∑' i, ENNReal.ofReal (‖A (complexRadialBasis b i)‖^2)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖A (complexRadialBasis b i)‖) hAs]
    exact ENNReal.ofReal_ne_top
  exact ⟨h.1, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) h.2⟩

theorem exists_torus_joint_retained_collar {ι : Type*} {c m κ : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hc : 0 < c) (hκ : 0 < κ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (N : ℝ) :
    ∃ R : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ t : ℝ, 0 < t →
        (∀ x, ∀ᵐ r ∂radialMeasure, R t x r =
          weightedCollarMultiplier (torusWeight B m κ N) t r *
            complexRadialHeat hc b e he t x r) ∧
        Summable (fun i => ‖R t (complexRadialBasis b i)‖^2) ∧
        collarHSSq (complexRadialBasis b) (R t) =
          ∫⁻ r, ENNReal.ofReal (torusWeight B m κ N r * Real.exp (-r^2/t) *
            spectralHeatDiagonal c b e (2*t) r) ∂radialMeasure) ∧
      ∀ T : ℝ, (∫⁻ t in Ioc (0 : ℝ) T,
        ENNReal.ofReal (1/(2*Real.pi*t)) * collarHSSq (complexRadialBasis b) (R t)) ≠ ⊤ := by
  obtain ⟨C, hC, hbound⟩ := torusWeight_log_growth (m := m) B hκ N
  exact exists_actual_joint_retained_collar hc hC b e he (torusWeight B m κ N)
    (torusWeight_aestronglyMeasurable B m N hκ)
    (fun r hr => (torusWeight_positive B hκ hr.1).le) hbound

theorem exists_torus_prepared_joint_collar {ι : Type*} {c m κ : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hc : 0 < c) (hκ : 0 < κ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (N : ℝ) :
    ∃ A : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ t : ℝ, 0 < t →
        (∀ x, ∀ᵐ r ∂radialMeasure, A t x r =
          weightedCollarMultiplier (torusWeight B m κ N) t r *
            complexRadialHeat hc b e he t x r) ∧
        Summable (fun i => ‖A t (complexRadialBasis b i)‖^2)) ∧
      ∀ D : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
        D.IsPositive → D ≠ 0 → ∀ T : ℝ, 0 < T →
          0 < (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (1/(2*Real.pi*t)) *
            preparedRadialTrace (complexRadialBasis b) (A t) D) ∧
          (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (1/(2*Real.pi*t)) *
            preparedRadialTrace (complexRadialBasis b) (A t) D) ≠ ⊤ := by
  obtain ⟨C, hC, hbound⟩ := torusWeight_log_growth (m := m) B hκ N
  exact exists_actual_prepared_joint_collar hc hC b e he (torusWeight B m κ N)
    (torusWeight_aestronglyMeasurable B m N hκ)
    (fun r hr => torusWeight_positive B hκ hr.1) hbound

/-- Matching sharp bare-collar rates for the actual literal torus
product and the actual charged Friedrichs heat operator. The lower
bound uses its proved annulus-bump spectral energy. -/
theorem exists_torus_bare_sharp_bounds {ι : Type*} {c m κ N : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hc : 0 < c)
    (hm : 0 < m) (hκ : 0 < κ) (hN : 0 ≤ N)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) :
    ∃ A : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2, ∃ C k : ℝ,
      0 < C ∧ 0 < k ∧
      (∀ t : ℝ, 0 < t →
        (∀ x, ∀ᵐ r ∂radialMeasure, A t x r =
          (Real.sqrt (torusWeight B m κ N r) : ℂ)*complexRadialHeat hc b e he t x r) ∧
        Summable (fun i => ‖A t (complexRadialBasis b i)‖^2) ∧
        Function.Injective (A t) ∧
        (t ≤ 1 → ‖A t‖^2 ≤ Real.exp (C*UV.ResumeCollarSpectral.collarScale t) ∧
          Real.log (∑' i, ‖A t (complexRadialBasis b i)‖^2) ≤
            C*UV.ResumeCollarSpectral.collarScale t)) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ‖A t‖^2 ∧
        k*UV.ResumeCollarSpectral.collarScale t ≤ Real.log (‖A t‖^2)) := by
  classical
  let A : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2 := fun t =>
    if ht : 0 < t then Classical.choose (exists_torus_bare_collar (m := m) B hc hκ ht b e he N)
    else 0
  have hA (t : ℝ) (ht : 0 < t) :=
    Classical.choose_spec (exists_torus_bare_collar (m := m) B hc hκ ht b e he N)
  have hreal (t : ℝ) (ht : 0 < t) : ∀ x, ∀ᵐ r ∂radialMeasure,
      A t x r = (Real.sqrt (torusWeight B m κ N r) : ℂ)*complexRadialHeat hc b e he t x r := by
    simpa only [A, dif_pos ht] using (hA t ht).1
  obtain ⟨L, hL, hbound⟩ := torusWeight_log_growth (m := m) B hκ N
  let F : ℝ → ℂ := fun r => Real.sqrt (torusWeight B m κ N r)
  have hF : AEStronglyMeasurable F radialMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (torusWeight_aestronglyMeasurable B m N hκ))
  have hFsq (r : ℝ) (hr : r ∈ Ioc 0 1) : ‖F r‖^2 ≤ Real.exp (logWeight L r) := by
    rw [show ‖F r‖^2 = torusWeight B m κ N r by
      simp only [F, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (torusWeight_positive B hκ hr.1).le]]
    exact hbound r hr
  obtain ⟨C, hC, hupper⟩ := exists_actual_bare_collar_sharp_upper hc hL b e he F hF hFsq
  obtain ⟨a, ha, hlower⟩ := torusWeight_exp_lower B hm hκ hN
  obtain ⟨k, hk, hsharp⟩ := actual_weighted_heat_operator_lower hc ha b e he A
    (torusWeight B m κ N) hlower hreal
  refine ⟨A, C, k, hC, hk, ?_, hsharp⟩
  intro t ht
  have hs : Summable (fun i => ‖A t (complexRadialBasis b i)‖^2) := by
    simpa only [A, dif_pos ht] using (hA t ht).2.1
  have hi : Function.Injective (A t) := by
    simpa only [A, dif_pos ht] using (hA t ht).2.2.1
  refine ⟨hreal t ht, hs, hi, ?_⟩
  intro ht1
  obtain ⟨T, hT, _, hNorm, _, hLog⟩ := hupper t ht ht1
  have hAT : A t = T := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [hreal t ht x, hT x] with r hAr hTr
    exact hAr.trans hTr.symm
  rw [hAT]
  exact ⟨hNorm, hLog⟩

end UV.ExpandedTorusDeterminant

end TorusCollarApplications

run_cmd do
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedTorusDeterminant.MomentumIndex,
    `UV.ExpandedTorusDeterminant.MomentumSpace,
    `UV.ExpandedTorusDeterminant.integerSquare,
    `UV.ExpandedTorusDeterminant.integerSquare_nonneg,
    `UV.ExpandedTorusDeterminant.integerVector,
    `UV.ExpandedTorusDeterminant.integerVector_norm_sq,
    `UV.ExpandedTorusDeterminant.heatLinkFactor,
    `UV.ExpandedTorusDeterminant.latticeVacuum,
    `UV.ExpandedTorusDeterminant.heatLinkFactor_one_le,
    `UV.ExpandedTorusDeterminant.heatLink_log_nonneg,
    `UV.ExpandedTorusDeterminant.log_one_add_le_rpow_div,
    `UV.ExpandedTorusDeterminant.mul_exp_neg_le_inv,
    `UV.ExpandedTorusDeterminant.heatLink_excess_bound,
    `UV.ExpandedTorusDeterminant.heatLink_log_linear_bound,
    `UV.ExpandedTorusDeterminant.heatLink_log_sharp_bound,
    `UV.ExpandedTorusDeterminant.gaussian_four_bound,
    `UV.ExpandedTorusDeterminant.lattice_log_summable,
    `UV.ExpandedTorusDeterminant.latticeVacuum_hasProd_exp,
    `UV.ExpandedTorusDeterminant.latticeVacuum_eq_exp,
    `UV.ExpandedTorusDeterminant.latticeVacuum_pos,
    `UV.ExpandedTorusDeterminant.latticeVacuum_log,
    `UV.ExpandedTorusDeterminant.heatLink_log_continuous,
    `UV.ExpandedTorusDeterminant.latticeLog_continuousAt,
    `UV.ExpandedTorusDeterminant.latticeVacuum_continuousOn,
    `UV.ExpandedTorusDeterminant.latticeVacuum_log_upper,
    `UV.ExpandedTorusDeterminant.latticeSquare,
    `UV.ExpandedTorusDeterminant.latticeSquare_coercive,
    `UV.ExpandedTorusDeterminant.torusVacuum,
    `UV.ExpandedTorusDeterminant.torusVacuum_eq_latticeVacuum,
    `UV.ExpandedTorusDeterminant.torusVacuum_positive,
    `UV.ExpandedTorusDeterminant.torusVacuum_hasProd,
    `UV.ExpandedTorusDeterminant.torusVacuum_logSeries_summable,
    `UV.ExpandedTorusDeterminant.torusVacuum_continuousOn,
    `UV.ExpandedTorusDeterminant.torusVacuum_log_upper,
    `UV.ExpandedTorusDeterminant.latticeBox,
    `UV.ExpandedTorusDeterminant.latticeBox_injective,
    `UV.ExpandedTorusDeterminant.latticeBox_square_bounds,
    `UV.ExpandedTorusDeterminant.latticeVacuum_log_box_lower,
    `UV.ExpandedTorusDeterminant.latticeVacuum_log_lower,
    `UV.ExpandedTorusDeterminant.latticeSquare_upper,
    `UV.ExpandedTorusDeterminant.torusVacuum_log_lower,
    `UV.ExpandedTorusDeterminant.torusVacuum_log_two_sided,
    `UV.ExpandedTorusDeterminant.latticeVacuum_log_uniform_positive,
    `UV.ExpandedTorusDeterminant.torusVacuum_log_lower_global,
    `UV.ExpandedTorusDeterminant.torusVacuum_exp_lower,
    `UV.ExpandedTorusDeterminant.torusWeight,
    `UV.ExpandedTorusDeterminant.torusWeight_positive,
    `UV.ExpandedTorusDeterminant.torusWeight_continuousOn,
    `UV.ExpandedTorusDeterminant.torusWeight_aestronglyMeasurable,
    `UV.ExpandedTorusDeterminant.torusWeight_log_growth,
    `UV.ExpandedTorusDeterminant.torusWeight_exp_lower,
    `UV.ExpandedTorusDeterminant.exists_torus_bare_collar,
    `UV.ExpandedTorusDeterminant.exists_torus_joint_retained_collar,
    `UV.ExpandedTorusDeterminant.exists_torus_prepared_joint_collar,
    `UV.ExpandedTorusDeterminant.exists_torus_bare_sharp_bounds]
  for name in roots do
    unless env.contains name do throwError "Missing literal torus-product declaration {name}"
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let generated := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedTorusDeterminant).isPrefixOf name ||
        name.toString.startsWith "_private.UV.ExpandedTorusDeterminant" then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
    for name in generated do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unapproved literal torus-product axiom {dependency}"
  Lean.logInfo m!"Literal torus-product roots passed: {roots.size} declarations"
  Lean.logInfo m!"Literal torus-product namespace audit passed: {generated.length} declarations"
  Lean.logInfo m!"Literal torus-product transitive axioms: {state.axioms.toList}"

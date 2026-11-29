import UV.ContinueOrderedCurrentRootEnvelope
import UV.ContinueTwoBandGradedPhoton

/-! Continuum photon lines after the rooted gauge split. The low scalar
remainder gains a spatial soft factor. The longitudinal high-frequency
mark retains its spatial momentum and the signed temporal primitive. -/

noncomputable section
open MeasureTheory Real
namespace UV.SectorPlane

inductive RootedScalarEnd where
  | low
  | longitudinal

def RootedScalarEnd.factor {v : ℝ} (e : RootedScalarEnd) (c : GradedGaugeCutoff v) (p ν : ℝ) : ℝ :=
  match e with
  | .low => min 1 p * (1 - c.theta ν)
  | .longitudinal => p * (c.theta ν / ν)

theorem RootedScalarEnd.bound {v : ℝ} (e : RootedScalarEnd) (c : GradedGaugeCutoff v)
    (hv : 0 < v) {p : ℝ} (hp : 0 ≤ p) (ν : ℝ) :
    |e.factor c p ν| ≤ ((1 + 2*v) + (1 + v⁻¹)) / (1 + |ν|) * ((1+p)*min 1 p) := by
  let d := min 1 p
  have hd : 0 ≤ d := le_min zero_le_one hp
  have hdp : d ≤ (1+p)*d := le_mul_of_one_le_left hd (by linarith)
  have hp' : p ≤ (1+p)*d := by
    by_cases h : p ≤ 1
    · simpa only [d,min_eq_right h] using hdp
    · simp only [d,min_eq_left (le_of_not_ge h),mul_one]; linarith
  have hl : 0 ≤ 1 - c.theta ν := sub_nonneg.mpr (c.range ν).2
  have hc := (c.end_bound hv (p := 0) le_rfl ν).2
  simp only [GradedGaugeCutoff.scalarEnd,add_zero,mul_one,one_mul] at hc
  cases e with
  | low =>
    rw [factor,abs_mul,abs_of_nonneg hd,abs_of_nonneg hl,mul_comm d]
    exact mul_le_mul ((le_add_of_nonneg_right (abs_nonneg _)).trans hc) hdp hd (by positivity)
  | longitudinal =>
    rw [factor,abs_mul,abs_of_nonneg hp,mul_comm p]
    exact mul_le_mul ((le_add_of_nonneg_left hl).trans hc) hp' hp (by positivity)

inductive RootedPhotonLine where
  | transverse (i j : Fin 3)
  | coulomb (first second : RootedScalarEnd)

def RootedPhotonLine.kind : RootedPhotonLine → OrderedPhotonKind
  | .transverse .. => .transverse
  | .coulomb .. => .coulomb

def RootedPhotonLine.value {v : ℝ} (e : RootedPhotonLine) (c : GradedGaugeCutoff v)
    (a : ℝ) (x : OSFourSpace) : ℝ :=
  let z := orderedPhotonChart x
  match e with
  | .transverse i j => orderedSpatialProjector i j z.2 * orderedTransverseEnvelope a z
  | .coulomb l r => exp (-(2*a*‖z.2‖)) * (l.factor c ‖z.2‖ z.1 * r.factor c ‖z.2‖ (-z.1)) / ‖z.2‖^2

theorem RootedPhotonLine.measurable {v a : ℝ} (e : RootedPhotonLine) (c : GradedGaugeCutoff v) :
    Measurable (e.value c a) := by
  have h := orderedPhotonChart.measurable
  have hk := measurable_snd.comp h
  have ht := measurable_fst.comp h
  have hθ := c.smooth.continuous.measurable
  cases e with
  | transverse i j =>
    exact ((measurable_orderedSpatialProjector i j).comp hk).mul ((measurable_orderedTransverseEnvelope a).comp h)
  | coulomb l r =>
    have he (L : RootedScalarEnd) {ν : OSFourSpace → ℝ} (hν : Measurable ν) :
        Measurable (fun x => L.factor c ‖(orderedPhotonChart x).2‖ (ν x)) := by
      cases L with
      | low => exact (measurable_const.min hk.norm).mul (measurable_const.sub (hθ.comp hν))
      | longitudinal => exact hk.norm.mul ((hθ.comp hν).div hν)
    exact ((Real.continuous_exp.measurable.comp (measurable_const.mul hk.norm).neg).mul
      ((he l ht).mul (he r ht.neg))).div (hk.norm.pow_const 2)

theorem RootedPhotonLine.bound {v a : ℝ} (e : RootedPhotonLine) (c : GradedGaugeCutoff v) (hv : 0<v)
    (x : OSFourSpace) :
    |e.value c a x| ≤ ((1+2*v)+(1+v⁻¹))^2 * e.kind.rootEnvelope a x := by
  let z := orderedPhotonChart x
  let K := (1+2*v)+(1+v⁻¹)
  have hK : 1 ≤ K := by dsimp [K]; linarith [inv_pos.mpr hv]
  cases e with
  | transverse i j =>
    change |orderedSpatialProjector i j z.2 * orderedTransverseEnvelope a z| ≤ K^2 * _
    rw [abs_mul,abs_of_nonneg (ordered_envelopes_nonneg a z).1]
    exact mul_le_mul_of_nonneg_right ((ordered_spatial_projector_bound i j _).trans (by nlinarith)) (ordered_envelopes_nonneg a z).1
  | coulomb l r =>
    let p := ‖z.2‖
    let D := K / (1+|z.1|) * ((1+p)*min 1 p)
    have h₁ : |l.factor c p z.1| ≤ D := l.bound c hv (norm_nonneg _) _
    have h₂ : |r.factor c p (-z.1)| ≤ D := by simpa only [abs_neg] using r.bound c hv (norm_nonneg _) (-z.1)
    have hd := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    change |exp (-(2*a*p)) * (_ * _) / p^2| ≤ K^2 * rootedCoulombEnvelope a z
    simp only [abs_div,abs_mul,abs_of_nonneg (exp_pos (-(2*a*p))).le,abs_of_nonneg (sq_nonneg p)]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (exp_pos _).le) (sq_nonneg p)).trans_eq
    rw [rooted_coulomb_formula]
    dsimp only [D,p]
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    ring

end UV.SectorPlane

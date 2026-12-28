import UV.MagneticBridgeTrace
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-! The local scalar expansion is unique. It is even and its constant after removing the two magnetic powers is exactly the scalar quadratic coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy
open scoped ENNReal Topology InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000

open private reduced reduced_loss reduced_series from UV.MagneticBridgeTrace
open private cardinalTerm from UV.ContinueNormalHolonomyMagnetic

theorem series_identify {p q : ℕ → ℝ} {f : ℝ → ℝ}
    (hp : ∀ᶠ x in 𝓝 (0:ℝ),HasSum (fun n => x^n*p n) (f x))
    (hq : ∀ᶠ x in 𝓝 (0:ℝ),HasSum (fun n => x^n*q n) (f x)) :
    p=q := by
  have toPower (a : ℕ → ℝ) (h : ∀ᶠ x in 𝓝 (0:ℝ),HasSum (fun n => x^n*a n) (f x)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa only [zero_add,smul_eq_mul,FormalMultilinearSeries.coeff_ofScalars] using h
  have he := (toPower p hp).eq_formalMultilinearSeries (toPower q hq)
  funext i
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun A : FormalMultilinearSeries ℝ ℝ ℝ => A.coeff i) he

theorem reverse_field (b s : ℝ) : scalarMagneticLoss (-b) s=scalarMagneticLoss b s := by
  have he : scalarSinhCardinal (-b*s)=scalarSinhCardinal (b*s) := by
    apply tsum_congr
    intro n
    simp only [cardinalTerm,neg_mul,pow_mul,neg_sq]
  rw [scalarMagneticLoss,scalarMagneticLoss,scalarMagneticDiagonal (-b),
    scalarMagneticDiagonal b,he]

theorem reduced_even (x : ℝ) : reduced (-x)=reduced x := by
  by_cases h : x=0
  · simp [h]
  have u := reduced_loss (-x) zero_lt_one
  have v := reduced_loss x zero_lt_one
  rw [neg_sq,mul_one,reverse_field] at u
  rw [mul_one] at v
  exact mul_left_cancel₀ (pow_ne_zero 2 h) (u.trans v.symm)

structure Expansion where
  coeff : ℕ → ℝ
  radius : ℝ
  pos : 0<radius
  leading : coeff 0=scalarMagneticQuadratic
  even : ∀ k : ℕ,Odd k → coeff k=0
  series : ∀ x : ℝ,|x|<radius → HasSum (fun k => x^k*coeff k) (reduced x)

theorem expansion_exists : Nonempty Expansion := by
  obtain ⟨a,ha,h⟩ := reduced_series
  have hg : ∀ᶠ x in 𝓝 (0:ℝ),HasSum (fun n => x^n*((-1)^n*a n)) (reduced x) := by
    have hl : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by simpa using
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).neg
    filter_upwards [hl.eventually h] with x hx
    rw [reduced_even] at hx
    refine hx.congr_fun ?_
    intro n
    rw [show -x=x*(-1) by ring,mul_pow,mul_assoc]
  have same := series_identify h hg
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨⟨a,r,hr,ha,?_,fun x hx => hb (by simpa using hx)⟩⟩
  intro n hn
  have h₁ : a n=(-1)^n*a n := congrFun same n
  rw [hn.neg_one_pow] at h₁
  linarith

def analyticLoss : Expansion := expansion_exists.some

theorem Expansion.evaluate (A : Expansion) {s b : ℝ} (hs : 0<s) (h : |b*s|<A.radius) :
    HasSum (fun k => b^(k+2)*A.coeff k*s^k) (scalarMagneticLoss b s) := by
  rw [←reduced_loss b hs]
  refine ((A.series _ h).mul_left (b^2)).congr_fun ?_
  intro k
  rw [pow_add,mul_pow]
  ring

end UV.HorizontalField
import UV.CriticalWilsonMixedNormRandom

/-! A subgaussian exceptional set by Markov at a real moment, uniform on the compact range. The exponent is set before integrating the determinant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
variable (h1 : σ≤1) (u : UnitVector V) (x z : V)
open UV.RelativeSoft.Chord
variable (X : Sample) {A : V → V} {U : ℝ}
variable {K : ℝ} (n : 0 ≤ U) (k : 0 ≤ K)

theorem markov {Z : Sample → ℝ} {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (b : Cap μ₄ p (fun X => ‖Z X‖ₑ) (ENNReal.ofReal a)) :
    μ₄ {X | exp 1*a ≤ Z X} ≤ ENNReal.ofReal (exp (-p)) := by
  let t := ENNReal.ofReal (exp 1*a)
  have nt : t ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have top : t ≠ ⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_left (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr nt)
    hp.le).ne' (ENNReal.rpow_ne_top_of_nonneg hp.le top)).mp
  have f : {X | exp 1*a ≤ Z X} ⊆ {X | t^p ≤ ‖Z X‖ₑ^p} := by
    intro X h
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((show exp 1*a ≤ Z X from h).trans (le_abs_self _))
  apply (mul_le_mul_left' (measure_mono f) _).trans
  apply (mul_meas_ge_le_lintegral (μ:=μ₄) (b.meas.pow_const p) (t^p)).trans
  apply b.bound.trans_eq
  rw [show t = ENNReal.ofReal (exp 1*a) from rfl,
    ENNReal.ofReal_rpow_of_nonneg ha.le hp.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,←ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow (exp_pos _).le ha.le,←Real.exp_mul,one_mul,mul_right_comm,←Real.exp_add,
    add_neg_cancel,Real.exp_zero,one_mul]

include n in
theorem exception : ∃ C : ℝ, 0<C ∧ ∀ {r σ K R : ℝ}, 0<r → r≤1 → 0<σ → σ≤1 → 0≤K → 2≤R →
    μ₄ {X | C * R * scale r σ K / σ^3 ≤ capY D s r σ U K X} ≤
      ENNReal.ofReal (exp (-(R^2))) := by
  obtain ⟨C,c,v⟩ := y_moments D s n
  refine ⟨exp 1*C,by positivity,?_⟩
  intro r σ K R hr r1 hs h1 k hR
  have ht : 0 < scale r σ K := lt_of_lt_of_le (inv_pos.mpr hs) (scale_parts hr hs K).1
  have a := v hr r1 hs h1 k (show 2 ≤ R^2 by nlinarith)
  rw [Real.sqrt_sq (show 0 ≤ R by linarith)] at a
  rw [show exp 1*C*R*scale r σ K/σ^3=exp 1*(C*R*scale r σ K/σ^3) by ring]
  have pr : 0 < R := by linarith
  exact markov (by positivity) (by positivity) a


end UV.CriticalWilson.MixedNorm

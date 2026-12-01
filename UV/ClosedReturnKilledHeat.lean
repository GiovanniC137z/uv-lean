import UV.ClosedReturnLiftedHeat
import UV.SeamResummedGaussian
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An interior minorant for the five-dimensional Dirichlet heat kernel
in the Hunt representation. The loss to the boundary is bounded for every
remaining heat time and every subprobability exit law. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Set Filter UV.SeamResummed UV.NeutralTipCharge
open scoped Topology ENNReal

def heatConstant : ℝ := π^((5:ℝ)/2)
private theorem heatConstant_pos : 0 < heatConstant := by unfold heatConstant; positivity

private theorem scaled_density {s : ℝ} (hs : 0<s) (x y : FiveSpace) :
    heatConstant * fiveHeatDensity s x y = (s^5)⁻¹ * exp (-((s^2)⁻¹ * ‖y-x‖^2)) := by
  change heatConstant * ((heatConstant*s^5)⁻¹ * _) = _
  rw [mul_inv_rev,←neg_mul]
  have h := heatConstant_pos.ne'
  field_simp

/-- A displacement of length at least one half bounds the density
uniformly over every positive remaining heat time. -/
theorem distant_density_upper {s : ℝ} (hs : 0<s) {z y : FiveSpace}
    (dist : 1/2 ≤ ‖y-z‖) :
    fiveHeatDensity s z y ≤ 384 / heatConstant := by
  rw [le_div_iff₀ heatConstant_pos,mul_comm,scaled_density hs]
  let a := (s^2)⁻¹ * ‖y-z‖^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  change (s^5)⁻¹*exp (-a) ≤ 384
  by_cases small : s≤1
  · have lo : (4*s^2)⁻¹ ≤ a := by
      dsimp [a]
      rw [mul_inv_rev]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg (‖y-z‖-1/2)]
    have p := (pow_le_pow_left₀ (by positivity : 0 ≤ (4*s^2)⁻¹) lo 3).trans
      (show a^3 ≤ 6*exp a by have h := Real.pow_div_factorial_le_exp a ha 3; norm_num at h; linarith)
    rw [exp_neg]
    have pos := exp_pos a
    field_simp [hs.ne',pos.ne'] at p ⊢
    nlinarith only [p,mul_nonneg (show 0≤s^5*(1-s) by exact mul_nonneg (pow_nonneg hs.le 5) (sub_nonneg.mpr small)) pos.le]
  · have h : 1 ≤ s^5 := one_le_pow₀ (le_of_not_ge small)
    exact (mul_le_one₀ (inv_le_one_of_one_le₀ h) (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr ha))).trans (by norm_num)

theorem exit_density_upper {s : ℝ} (hs : 0<s) {z y : FiveSpace}
    (hz : ‖z‖=1) (hy : ‖y‖≤1/2) : fiveHeatDensity s z y ≤ 384 / heatConstant := by
  apply distant_density_upper hs
  have tri := norm_sub_le y (y-z)
  rw [sub_sub_cancel,hz] at tri
  linarith

/-- For endpoints in the shrinking central ball the free density is
uniformly larger than the maximal loss at the boundary. -/
theorem central_density_lower {s a : ℝ} (ha : 0<a) (cap : a≤1/16) (hs : s ∈ Icc a (2*a))
    {x y : FiveSpace} (hx : ‖x‖≤a/2) (hy : ‖y‖≤a/2) :
    768 / heatConstant ≤ fiveHeatDensity s x y := by
  have sp := ha.trans_le hs.1
  rw [div_le_iff₀ heatConstant_pos,mul_comm,scaled_density sp]
  have dist : ‖y-x‖ ≤ s := (norm_sub_le y x).trans (by linarith [hs.1])
  have arg : (s^2)⁻¹ * ‖y-x‖^2 ≤ 1 := by
    rw [inv_mul_eq_div,div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) dist _
  have ex : 1/3 ≤ exp (-((s^2)⁻¹ * ‖y-x‖^2)) := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr arg).trans (by linarith [exp_one_lt_d9]))
  have small : s ≤ 1/8 := by linarith [hs.2]
  have scale := pow_le_pow_left₀ sp.le small 5
  have inv : (8:ℝ)^5 ≤ (s^5)⁻¹ := by
    have h := inv_anti₀ (pow_pos sp 5) scale
    norm_num at h ⊢
    exact h
  exact (by norm_num : (768:ℝ) ≤ 8^5*(1/3)).trans (mul_le_mul inv ex (by norm_num) (by positivity))

/-- The Hunt subtraction uses the exit location and the positive scale
remaining at exit. Mass at or after the observation time is omitted. -/
def huntDensity {Ω : Type*} [MeasurableSpace Ω] (exit : Measure Ω)
    (scale : Ω → ℝ) (location : Ω → FiveSpace) (s : ℝ) (x y : FiveSpace) : ℝ :=
  fiveHeatDensity s x y - ∫ ω, fiveHeatDensity (scale ω) (location ω) y ∂exit

theorem hunt_density_lower {Ω : Type*} [MeasurableSpace Ω] (exit : Measure Ω)
    (mass : exit univ ≤ 1) (scale : Ω → ℝ) (location : Ω → FiveSpace)
    (mScale : Measurable scale) (mLoc : Measurable location)
    (admitted : ∀ᵐ ω ∂exit, 0<scale ω ∧ ‖location ω‖=1)
    {s a : ℝ} (ha : 0<a) (cap : a≤1/16) (hs : s ∈ Icc a (2*a))
    {x y : FiveSpace} (hx : ‖x‖≤a/2) (hy : ‖y‖≤a/2) :
    384 / heatConstant ≤ huntDensity exit scale location s x y := by
  letI : IsFiniteMeasure exit := ⟨mass.trans_lt (by norm_num)⟩
  have bd : ∀ᵐ ω ∂exit, fiveHeatDensity (scale ω) (location ω) y ≤ 384/heatConstant :=
    admitted.mono fun ω h => exit_density_upper h.1 h.2 (by linarith)
  have c0 : 0 ≤ 384 / heatConstant := by have := heatConstant_pos; positivity
  have loss : (∫ ω, fiveHeatDensity (scale ω) (location ω) y ∂exit) ≤ 384/heatConstant := by
    have nn : ∀ᵐ ω ∂exit, 0≤fiveHeatDensity (scale ω) (location ω) y :=
      admitted.mono fun ω h => by unfold fiveHeatDensity; have := h.1; positivity
    have ok : Integrable (fun ω => fiveHeatDensity (scale ω) (location ω) y) exit :=
      (integrable_const (384/heatConstant)).mono' (by unfold fiveHeatDensity; fun_prop)
        ((bd.and nn).mono fun _ h => (Real.norm_of_nonneg h.2).trans_le h.1)
    have bound := integral_mono_ae ok (integrable_const (384/heatConstant)) bd
    rw [integral_const,smul_eq_mul] at bound
    have m : exit.real univ ≤ 1 := by simpa [measureReal_def] using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠⊤) mass
    exact bound.trans (mul_le_of_le_one_left c0 m)
  unfold huntDensity
  calc _ = 768/heatConstant - 384/heatConstant := by ring
       _ ≤ _ := sub_le_sub (central_density_lower ha cap hs hx hy) loss

end UV.ClosedReturn

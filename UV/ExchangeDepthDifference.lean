import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import UV.SwitchedFinishResult

/-! One-sided charge differences for a single signed sector. The finite step bound uses only the zero-order mass. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def fd (h : ℝ) (F : ℝ→ℝ) : ℕ→ℝ→ℝ
  | 0 => F
  | n+1 => fun x => (fd h F n x - fd h F n (x+h))/h

def cap (h y : ℝ) := (1-exp (-(h*y)))/h

def lap (μ : Measure Ω) (w c : Ω→ℝ) (x : ℝ) :=
  ∫ q,w q * exp (-(x*c q)) ∂μ

def tested (w c : Ω→ℝ) (h : ℝ) (n : ℕ) (x : ℝ) (q : Ω) :=
  w q * exp (-(x*c q)) * cap h (c q)^n

theorem cap_bounds {h y : ℝ} (p : 0<h) (q : 0≤y) :
    0≤cap h y ∧ cap h y ≤ 1/h ∧ cap h y ≤ y := by
  have e := Real.exp_pos (-(h*y))
  have u := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.le q))
  unfold cap
  exact ⟨div_nonneg (by linarith) p.le,div_le_div_of_nonneg_right (by linarith) p.le,
    (div_le_iff₀ p).mpr (by linarith [Real.add_one_le_exp (-(h*y))])⟩

theorem cap_limit (y : ℝ) : Tendsto (fun h=>cap h y) (𝓝[>] 0) (𝓝 y) := by
  have d : HasDerivAt (fun h:ℝ => 1-exp (-(h*y))) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const y).neg.exp.const_sub (1:ℝ))
  have t := d.tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  simpa [cap,div_eq_mul_inv,mul_comm,smul_eq_mul] using t

variable {w c : Ω→ℝ}

theorem tested_int (iw : Integrable w μ) (mc : Measurable c) (pc : ∀ q,0≤c q)
    {h x : ℝ} (ph : 0<h) (px : 0≤x) (n : ℕ) : Integrable (tested w c h n x) μ := by
  apply (iw.norm.mul_const ((1/h)^n)).mono'
  · have me : Measurable (fun q => exp (-(x*c q))*cap h (c q)^n) := by
      unfold cap
      fun_prop
    unfold tested
    simp only [mul_assoc]
    exact iw.aestronglyMeasurable.mul me.aestronglyMeasurable
  apply ae_of_all
  intro q
  have a := cap_bounds ph (pc q)
  have b := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg px (pc q)))
  unfold tested
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (pow_nonneg a.1 _)]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) b)
    (pow_le_pow_left₀ a.1 a.2.1 _) (pow_nonneg a.1 _) (norm_nonneg _)

theorem fd_lap (iw : Integrable w μ) (mc : Measurable c) (pc : ∀ q,0≤c q)
    {h : ℝ} (ph : 0<h) (n : ℕ) {x : ℝ} (px : 0≤x) :
    fd h (lap μ w c) n x = ∫ q,tested w c h n x q ∂μ := by
  induction n generalizing x with
  | zero => simp [fd,lap,tested]
  | succ n ih =>
    simp only [fd]
    rw [ih px,ih (add_nonneg px ph.le),←integral_sub (tested_int iw mc pc ph px n)
      (tested_int iw mc pc ph (add_nonneg px ph.le) n),←integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    simp only [Pi.sub_apply,tested,cap]
    rw [add_mul,neg_add,Real.exp_add,pow_succ]
    ring

theorem fd_zero (iw : Integrable w μ) (mc : Measurable c) (pc : ∀ q,0≤c q)
    {h : ℝ} (ph : 0<h) (n : ℕ) :
    fd h (lap μ w c) n 0 = ∫ q,w q * cap h (c q)^n ∂μ := by
  simpa [tested] using fd_lap iw mc pc ph n (le_refl 0)

end UV.BandExchange

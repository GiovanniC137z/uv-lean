import UV.ExchangeDepthClockLimit
import UV.ExchangeDepthInsertions

/-! Time slicing the occupation potential inside a joint integral over ordered times, all lifts and the full normal path. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω→RadialHistory T} {N : Ω→ℝ→ℝ}

def occupationFactor (p : Ω→RadialHistory T) (N : Ω→ℝ→ℝ) (ℓ : ℤ) (n : ℕ) (q : Ω) :=
  angularSlice T n ℓ (N q) (projectGrid n (p q))

theorem occupation_meas (mp : Measurable p) (m : Measurable (Function.uncurry N)) (ℓ : ℤ) (n : ℕ) :
    Measurable (occupationFactor p N ℓ n) := by
  have v : Measurable (fun w : Ω × ℝ => projectGrid n (p w.1) (cellIndex T n w.2)) :=
    (cell_eval T n).comp ((((proj_meas n).comp mp).comp measurable_fst).prodMk measurable_snd)
  have h : Measurable (fun q => gridClock T n (N q) (projectGrid n (p q))) :=
    (((m.pow_const (2:ℕ)).mul (v.inv.pow_const (8:ℕ)))).stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_const.mul h).neg.exp

theorem sliced (hT : 0<T) (mp : Measurable p) (m : Measurable (Function.uncurry N))
    (b : ∀ q v, |N q v|≤2) (ℓ : ℤ)
    {F : Ω→ℂ} (i : Integrable F μ) :
    Tendsto (fun n => ∫ q,F q*(occupationFactor p N ℓ n q:ℂ) ∂μ) atTop
      (𝓝 (∫ q,F q*(exp (-((ℓ:ℝ)^2*ang (p q) (N q))):ℂ) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun q => ‖F q‖)
  · intro n
    exact i.aestronglyMeasurable.mul
      (occupation_meas mp m ℓ n).complex_ofReal.aestronglyMeasurable
  · exact i.norm
  · intro n
    exact ae_of_all _ fun q => by
      rw [norm_mul,Complex.norm_real,occupationFactor,angularSlice,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (sq_nonneg _) (gridClock_nn T n (N q) _))))
  apply ae_of_all
  intro q
  have c : Continuous (fun x:ℝ=>F q * (exp (-((ℓ:ℝ)^2*x)):ℂ)) := by fun_prop
  exact (c.tendsto _).comp (charge_clock hT (m.comp (measurable_prodMk_left (x:=q))) (b q) (p q))

def unswitched (w y l : Ω→ℝ) (e b : ℝ) (q : Ω) :=
  (w q:ℂ) * (exp (-(e^2*y q)):ℂ) * Complex.exp (↑(e*(b*l q))*Complex.I)

theorem no_clock_int {w y l : Ω→ℝ} (i : Integrable w μ) (my : Measurable y)
    (ml : Measurable l) (py : ∀ q,0≤y q) (e b : ℝ) :
    Integrable (unswitched w y l e b) μ := by
  have m : Measurable (fun q => (exp (-(e^2*y q)):ℂ) * Complex.exp (↑(e*(b*l q))*Complex.I)) := by
    fun_prop
  apply i.norm.mono'
  · unfold unswitched
    simp only [mul_assoc] at m ⊢
    exact i.ofReal.aestronglyMeasurable.mul m.aestronglyMeasurable
  exact ae_of_all _ fun q => by
    rw [unswitched,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (py _))))

end UV.BandExchange

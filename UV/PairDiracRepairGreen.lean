import UV.PairDiracRepairBoundary

/-! Uniform operator-norm bounds up to the actual endpoint faces. Both one-sided values at the discontinuity are bounded independently of momentum and hopping strength. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

scoped instance spinMeasurable : MeasurableSpace Spin := borel Spin
scoped instance spinBorel : BorelSpace Spin := ⟨rfl⟩

variable (p : Fibre) {T : ℝ}

theorem sandwich_bound (hT : 0≤T) {x y : ℝ} (h : |x|+|y| ≤ T)
    {M : Spin} (hM : ‖M‖ ≤ 1) :
    ‖(closing p T:ℂ)⁻¹ • (evol p x * M * evol p y)‖ ≤ 2 := by
  have hc := zero_lt_one.trans_le (closing_pos p hT).1
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,inv_mul_le_iff₀ hc]
  calc
    _ ≤ ‖evol p x * M‖ * ‖evol p y‖ := norm_mul_le _ _
    _ ≤ (exp (freq p*|x|)*1)*exp (freq p*|y|) :=
      mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (evol_norm p x) hM (norm_nonneg _) (exp_pos _).le))
        (evol_norm p y) (norm_nonneg _) (by positivity)
    _ ≤ exp (freq p*T) := by
      rw [mul_one,←exp_add,←mul_add]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (freq_pos p).le)
    _ ≤ _ := by rw [mul_comm (closing p T)]; exact (closing_pos p hT).2

theorem green_bound {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖green p T t s‖ ≤ 2 := by
  have hT := ht.1.trans ht.2
  unfold green
  split_ifs with h
  · refine sandwich_bound p hT ?_ particle_norm
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_neg,abs_of_nonneg hs.1]
    linarith
  rw [adv,norm_neg]
  refine sandwich_bound p hT ?_ hole_norm
  rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith

theorem green_meas (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => green p T z.1 z.2) := by
  have hu : Continuous (evol p) := continuous_iff_continuousAt.mpr
    fun x => (evol_step p x).continuousAt
  have h₁ : Continuous (fun z : ℝ × ℝ => ret p T z.1 z.2) := by unfold ret; fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ => adv p T z.1 z.2) := by unfold adv; fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    h₁.measurable h₂.measurable

end UV.FixedShell

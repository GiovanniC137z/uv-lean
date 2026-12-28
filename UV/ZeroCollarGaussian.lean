import UV.ZeroCollarModes
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Sharp two-sided rectangle rule for the radial Dirichlet heat sum. Exactly one missing constant-mode term is allowed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

def tailGauss (b : ℝ) (k : ℕ) := exp (-b*((k:ℝ)+1)^2)

theorem gauss_rectangle {b : ℝ} (hb : 0<b) :
    Summable (tailGauss b) ∧ (∑' k,tailGauss b k) ≤ √(π/b)/2 ∧
      √(π/b)/2 ≤ 1+∑' k,tailGauss b k := by
  let F := fun x : ℝ => exp (-b*x^2)
  have hi : Integrable F := integrable_exp_neg_mul_sq hb
  have ha (m : ℕ) : AntitoneOn F (Icc (0:ℝ) (0+m)) :=
    fun _ hx _ _ h => exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.1 h 2) (by linarith))
  have hu (m : ℕ) : ∑ k∈Finset.range m,tailGauss b k ≤ ∫ x in (0:ℝ)..m,F x := by
    simpa only [zero_add,Nat.cast_add,Nat.cast_one,F,tailGauss] using (ha m).sum_le_integral
  have hl (m : ℕ) : (∫ x in (0:ℝ)..m,F x) ≤ 1+∑ k∈Finset.range m,tailGauss b k := by
    have h₀ := (ha m).integral_le_sum
    simp only [zero_add] at h₀
    apply h₀.trans
    have he : ∑ k∈Finset.range (m+1),F k = 1+∑ k∈Finset.range m,tailGauss b k := by
      rw [Finset.sum_range_succ']
      simp [F,tailGauss,add_comm]
    rw [←he,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (exp_nonneg _)
  have he : (∫ x in Ioi (0:ℝ),F x)=√(π/b)/2 := integral_gaussian_Ioi b
  have H (s : Finset ℕ) : ∑ k∈s,tailGauss b k ≤ √(π/b)/2 := by
    let m := s.sup id+1
    have hs : s ⊆ Finset.range m := fun i h => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f:=id) h))
    apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => exp_nonneg _)).trans
    apply (hu m).trans
    rw [intervalIntegral.integral_of_le (by positivity : 0≤(m:ℝ)),←he]
    exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => exp_nonneg _)
      (Eventually.of_forall fun _ h => h.1)
  have hs : Summable (tailGauss b) := summable_of_sum_le (fun _ => exp_nonneg _) H
  have hc := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hi.integrableOn
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [he] at hc
  exact ⟨hs,le_of_tendsto hs.hasSum (.of_forall H),
    le_of_tendsto_of_tendsto hc (tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat)
      (.of_forall hl)⟩

end UV.QuarticTrace
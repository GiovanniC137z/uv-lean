import UV.PairDiracTemperature
import UV.PairDiracPolarDerivative

/-! Absolute integration of a finite-section coefficient over proper
time. Bounds for the next derivative are global on the Hermitian
slice. No small-time cutoff enters. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {m L : ℝ} (d N : ℕ) {B : Mat J} (V : ι → Mat J) (S : Finset ι)

def massWeight (L m t : ℝ) := W d L t/(2*t)*Real.exp (-(m^2)*t)
def timeBill (L m t : ℝ) := massWeight d L m t*(Real.sqrt t)^N
def evolved (L m : ℝ) (B : Mat J) (t : ℝ) :=
  (massWeight d L m t:ℂ) • coefficient .closed (Real.sqrt t • B)
    (fun i => ((Real.sqrt t:ℝ):ℂ) • V i) S

theorem bill_meas (L m : ℝ) : Measurable (timeBill d N L m) := by
  have hw := W_measurable d L
  unfold timeBill massWeight
  fun_prop

theorem bill_int (hL : 0<L) (hm : 0<m) : Integrable (timeBill d N L m) dt := by
  refine ((cost_int d le_rfl hL hm).add (cost_int d (N:=N+2) (by omega) hL hm)).mono'
    (bill_meas _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0<t := ht
  have hw := (W_le d hL ht').1
  have hh : 0≤massWeight d L m t := by unfold massWeight;positivity
  have he (n : ℕ) : cost d (n+2) L m t=massWeight d L m t*t^n := by
    rw [cost,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ ht'.ne')]
    rfl
  have h : (Real.sqrt t)^N ≤ 1+t^N := by
    rcases le_total t 1 with h|h
    · exact (pow_le_one₀ (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr h)).trans
        (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg t) (Real.sqrt_le_iff.mpr ⟨ht'.le,by nlinarith⟩) _).trans
      (le_add_of_nonneg_left zero_le_one)
  simp only [Pi.add_apply,timeBill,Real.norm_of_nonneg (mul_nonneg hh (pow_nonneg
    (Real.sqrt_nonneg t) N)),he N,show cost d 2 L m t=massWeight d L m t from
      by simpa only [pow_zero,mul_one] using he 0]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h hh

theorem evolved_eq (L m : ℝ) (B : Mat J) (t : ℝ) :
    evolved d V S L m B t=(timeBill d S.card L m t:ℂ) •
      coefficient .closed (Real.sqrt t • B) V S := by
  rw [evolved,timeBill,Complex.ofReal_mul,Complex.ofReal_pow,MulAction.mul_smul]
  by_cases h : S=∅
  · subst S
    rw [Finset.card_empty,pow_zero,one_smul]
    congr 1
    exact source_local _ _ (by simp)
  rw [coefficient_scale _ _ h,Finset.prod_const]

variable [Nonempty J]
theorem evolved_meas (L m : ℝ) (h : IsHermitian B) :
    AEStronglyMeasurable (evolved d V S L m B) dt := by
  conv => arg 1;ext t;rw [evolved_eq]
  exact (Complex.continuous_ofReal.measurable.comp (bill_meas _ _ _ _)).aestronglyMeasurable.smul
    ((closed_cont V S h).comp Real.continuous_sqrt).aestronglyMeasurable

end UV.PairPlane.Diagonal

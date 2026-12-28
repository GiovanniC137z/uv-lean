import UV.ExchangeDepthInsertions
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact pathwise electric powers, before integration. No exchange of a series with an infinite moment is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] (P : ChartLaw Ω)
def electric (j n : ℕ) := 2*n+j

def coefficient (j n : ℕ) (q : Ω) : ℂ :=
  Complex.I^j * (-1:ℂ)^n * (bare P n j q:ℂ)/(n.factorial:ℂ)

theorem local_series (e : ℝ) (q : Ω) (j : ℕ) :
    HasSum (fun n => coefficient P j n q * (e:ℂ)^electric j n)
      ((Complex.I*e)^j*entry P j e 0 q) := by
  let a := (-(e^2*P.y q):ℝ)
  have s : HasSum (fun n : ℕ => (a:ℂ)^n/(n.factorial:ℂ)) (exp a:ℂ) := by
    rw [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ (a:ℂ)
  rw [entry,zero_mul,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,←mul_assoc]
  refine (s.mul_left ((Complex.I*e)^j*(marksAt P j q:ℂ))).congr_fun ?_
  intro n
  simp only [a,coefficient,bare,electric,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,
    pow_add,pow_mul,show -((e:ℂ)^2*↑(P.y q))=(-1:ℂ)*((e:ℂ)^2*↑(P.y q)) from
      (neg_one_mul _).symm,mul_pow]
  ring

theorem signed_vacuum (q : Ω) :
    -coefficient P 0 55 q = ((bare P 55 0 q / (Nat.factorial 55:ℝ):ℝ):ℂ) := by
  rw [coefficient,pow_zero,(show Odd 55 from ⟨27,rfl⟩).neg_one_pow]
  push_cast
  ring

theorem signed_response (q : Ω) :
    -coefficient P 2 59 q = -((bare P 59 2 q / (Nat.factorial 59:ℝ):ℝ):ℂ) := by
  rw [coefficient,Complex.I_sq,(show Odd 59 from ⟨29,rfl⟩).neg_one_pow]
  push_cast
  ring

theorem coefficient_int (h : full P) (j n : ℕ) :
    Integrable (coefficient P j n) P.μ :=
  ((h n j).ofReal.const_mul (Complex.I^j*(-1:ℂ)^n)).div_const _

theorem coefficient_norm {j : ℕ} (hj : Even j) (n : ℕ) (q : Ω) :
    ‖coefficient P j n q‖=bare P n j q/(n.factorial:ℝ) := by
  have p : 0≤bare P n j q := mul_nonneg (mark_nn P hj _) (pow_nonneg (P.py _) _)
  simp [coefficient,norm_pow,Real.norm_of_nonneg p]

theorem coefficient_diverges {j : ℕ} (hj : Even j) {n : ℕ} (inf : absMass P n j=⊤) :
    ¬Integrable (coefficient P j n) P.μ := by
  intro i
  have v : Integrable (bare P n j) P.μ := by
    refine (i.norm.mul_const (n.factorial:ℝ)).congr ?_
    apply ae_of_all
    intro q
    change ‖coefficient P j n q‖ * (n.factorial:ℝ)=bare P n j q
    rw [coefficient_norm P hj,div_mul_cancel₀ _ (by positivity)]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt v.2 |>.ne inf

end UV.BandExchange

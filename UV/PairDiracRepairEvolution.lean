import UV.PairDiracRepairSpin

/-! The constant charged generator at one reciprocal mode, with its actual slab transfer at arbitrary hopping. The transfer length is the full slab length. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Fibre where
  m : ℝ
  τ : ℝ
  g : ℝ
  k : K
  hm : 0 < m
  ht : 0 < τ

variable (p : Fibre)

def generator := repairHamiltonian p.m p.τ p.g p.k
def freq := repairSlotEnergy p.m p.τ p.g p.k
def kinetic := diagonal p.m p.τ p.k
def mixing := alpha (vhop p.g p.τ p.k)
def evol := repairSlabTransfer p.m p.τ p.g p.k
def closing (T : ℝ) := cosh (freq p*T) + sinh (freq p*T)/freq p * kinetic p

theorem generator_split :
    generator p = (kinetic p : ℂ) • beta + mixing p := decouple p.ht _ _ _

theorem freq_pos : 0 < freq p := p.hm.trans_le (repair_slot_energy_lower p.hm p.ht.le _ _)
theorem kinetic_pos : 0 < kinetic p := p.hm.trans_le (repair_diagonal_lower p.hm p.ht.le _)
theorem generator_norm : ‖generator p‖ = freq p := clifford_norm _
theorem generator_sq : generator p * generator p = ((freq p^2:ℝ):ℂ) • (1:Spin) :=
  diracSlash_sq _

theorem evol_zero : evol p 0 = 1 := repair_slab_transfer_zero ..
theorem evol_formula (t : ℝ) : evol p t =
    (cosh (freq p*t):ℂ) • (1:Spin) - ((sinh (freq p*t)/freq p:ℝ):ℂ) • generator p := rfl

theorem evol_step (t : ℝ) :
    HasDerivAt (evol p) (-(generator p * evol p t)) t :=
  repair_slab_transfer_equation p.hm p.ht.le _ _ _

theorem evol_add (u v : ℝ) : evol p (u+v) = evol p u * evol p v := by
  have hr : (freq p:ℂ) ≠ 0 := by exact_mod_cast (freq_pos p).ne'
  rw [evol_formula,evol_formula,evol_formula,mul_add,Real.cosh_add,Real.sinh_add]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_smul,one_mul,mul_one,generator_sq]
  push_cast
  match_scalars
  all_goals field_simp
  all_goals ring

theorem evol_norm (t : ℝ) : ‖evol p t‖ ≤ exp (freq p*|t|) := by
  have hp := freq_pos p
  have h : |sinh (freq p*t)| = sinh (freq p*|t|) := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hp.le ht)),abs_of_nonneg ht]
    rw [abs_of_nonpos ht,mul_neg,Real.sinh_neg]
    have h₁ := sinh_nonneg_iff.mpr (mul_nonneg hp.le (neg_nonneg.mpr ht))
    rw [mul_neg,Real.sinh_neg] at h₁
    rw [abs_of_nonpos (neg_nonneg.mp h₁)]
  rw [evol_formula]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,norm_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (cosh_pos _).le,Real.norm_eq_abs,abs_div,abs_of_pos hp,generator_norm,
    div_mul_cancel₀ _ hp.ne',h,← Real.cosh_add_sinh]
  have hh : cosh (freq p*|t|) = cosh (freq p*t) := by
    rw [←Real.cosh_abs (freq p*t),abs_mul,abs_of_pos hp]
  rw [hh]

theorem closing_pos {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ closing p T ∧ exp (freq p*T) ≤ 2 * closing p T := by
  have hh := (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).2
  refine ⟨hh,?_⟩
  have h := mul_nonneg (div_nonneg
    (sinh_nonneg_iff.mpr (mul_nonneg (freq_pos p).le hT)) (freq_pos p).le) (kinetic_pos p).le
  rw [closing,Real.cosh_eq]
  linarith [exp_pos (-(freq p*T))]

end UV.FixedShell

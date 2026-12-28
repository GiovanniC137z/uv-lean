import UV.PairDiracRepairResolvent
import UV.PairDiracRepairVacuum

/-! The free diagonal Green kernel is one-sided in each slot. This accounts for the empty, normal-ordered preparation in the relative determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

theorem emp_kinetic : kinetic (empty p) = kinetic p := rfl
theorem emp_freq : freq (empty p) = kinetic p := by
  rw [←generator_norm,unperturbed,norm_smul,beta_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (kinetic_pos p).le]

theorem emp_closing : closing (empty p) T = exp (kinetic p*T) := by
  rw [closing,emp_freq,emp_kinetic,div_mul_cancel₀ _ (kinetic_pos p).ne',Real.cosh_add_sinh]

theorem beta_hole : beta * hole = -hole ∧ hole * beta = -hole := by
  rw [hole_expr,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,one_mul,beta_sq]
  constructor <;> module

theorem beta_particle : beta * particle = particle ∧ particle * beta = particle := by
  rw [particle_expr,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,beta_sq]
  constructor <;> module

theorem positive_slot (t : ℝ) :
    evol (empty p) t * particle = (exp (-(kinetic p*t)):ℂ) • particle ∧
    particle * evol (empty p) t = (exp (-(kinetic p*t)):ℂ) • particle := by
  rw [evol_formula,emp_freq,unperturbed,←Real.cosh_sub_sinh]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    beta_particle.1,beta_particle.2,smul_smul,←Complex.ofReal_mul,
    div_mul_cancel₀ _ (kinetic_pos p).ne',Complex.ofReal_sub,sub_smul,and_self]

theorem negative_slot (t : ℝ) :
    evol (empty p) t * hole = (exp (kinetic p*t):ℂ) • hole ∧
    hole * evol (empty p) t = (exp (kinetic p*t):ℂ) • hole := by
  rw [evol_formula,emp_freq,unperturbed,←Real.cosh_add_sinh]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    beta_hole.1,beta_hole.2,smul_smul,←Complex.ofReal_mul,
    div_mul_cancel₀ _ (kinetic_pos p).ne',Complex.ofReal_add,add_smul,smul_neg,sub_neg_eq_add,and_self]

theorem ret_free (t s : ℝ) :
    ret (empty p) T t s = (exp (-(kinetic p*(t-s))):ℂ) • particle := by
  rw [ret,emp_closing,(positive_slot p _).1,smul_mul_assoc,(positive_slot p _).2,
    smul_smul,smul_smul,←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_mul,←exp_neg,
    ←exp_add,←exp_add]
  rw [show -(kinetic p*T)+ -(kinetic p*(t-T)) + -(kinetic p*(-s)) = -(kinetic p*(t-s)) by ring]

theorem adv_free (t s : ℝ) :
    adv (empty p) T t s = -((exp (kinetic p*(t-s)):ℂ) • hole) := by
  rw [adv,emp_closing,(negative_slot p _).1,smul_mul_assoc,(negative_slot p _).2,
    smul_smul,smul_smul,←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_mul,←exp_neg,
    ←exp_add,←exp_add]
  rw [show -(kinetic p*T)+kinetic p*t+kinetic p*(T-s)=kinetic p*(t-s) by ring]

theorem free_green (t s : ℝ) : green (empty p) T t s =
    if s≤t then (exp (-(kinetic p*(t-s))):ℂ) • particle
      else -((exp (kinetic p*(t-s)):ℂ) • hole) := by
  rw [green,ret_free,adv_free]

end UV.FixedShell

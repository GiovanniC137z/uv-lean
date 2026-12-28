import UV.PairDiracRepairEvolution

/-! Onsite particle at the initial face and hole at the terminal face. Both branches are written in numerically stable order with a common nonzero denominator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

def ret (t s : ℝ) := (closing p T:ℂ)⁻¹ •
  (evol p (t-T) * particle * evol p (-s))
def adv (t s : ℝ) := -((closing p T:ℂ)⁻¹ •
  (evol p t * hole * evol p (T-s)))
def green (t s : ℝ) := if s≤t then ret p T t s else adv p T t s

theorem glue :
    evol p (-T) * particle + hole * evol p T = (closing p T:ℂ) • (1:Spin) := by
  have hop : generator p * particle - hole * generator p =
      (kinetic p:ℂ) • (1:Spin) := opposite ..
  rw [evol_formula,evol_formula,mul_neg,Real.cosh_neg,Real.sinh_neg,neg_div,
    sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have h : (closing p T:ℂ) • (1:Spin) =
      (cosh (freq p*T):ℂ) • (particle+hole) + ((sinh (freq p*T)/freq p:ℝ):ℂ) •
      (generator p * particle - hole * generator p) := by
    rw [hop,spin_pair,smul_smul,closing,Complex.ofReal_add,Complex.ofReal_mul,add_smul]
  rw [h,Complex.ofReal_neg]
  module

theorem jumps (hT : 0 ≤ T) (t s : ℝ) :
    ret p T t s - adv p T t s = evol p (t-s) := by
  have hc : (closing p T:ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (closing_pos p hT).1).ne'
  have he := congrArg (fun M : Spin => evol p t * M * evol p (-s)) (glue p T)
  dsimp only at he
  rw [mul_add,add_mul,←mul_assoc,←evol_add,
    mul_assoc (evol p t) (hole * evol p T),mul_assoc hole,←evol_add,←mul_assoc (evol p t) hole,
    mul_smul_comm,mul_one,smul_mul_assoc,←evol_add] at he
  rw [ret,adv,sub_neg_eq_add,←smul_add,sub_eq_add_neg t T,sub_eq_add_neg T s,
    he,inv_smul_smul₀ hc,sub_eq_add_neg]

theorem initial (s : ℝ) : particle * adv p T 0 s = 0 := by
  rw [adv,evol_zero,one_mul,mul_neg,mul_smul_comm,←mul_assoc,particle_hole,
    zero_mul,smul_zero,neg_zero]

theorem terminal (s : ℝ) : hole * ret p T T s = 0 := by
  rw [ret,sub_self,evol_zero,one_mul,mul_smul_comm,←mul_assoc,hole_particle,
    zero_mul,smul_zero]

theorem jump_diagonal (hT : 0≤T) (t : ℝ) : ret p T t t - adv p T t t = 1 := by
  rw [jumps p T hT,sub_self,evol_zero]

theorem pull_left (t u s : ℝ) :
    evol p (t-u) * ret p T u s = ret p T t s ∧
    evol p (t-u) * adv p T u s = adv p T t s := by
  have h₁ : t-u+(u-T)=t-T := by ring
  have h₂ : t-u+u=t := sub_add_cancel _ _
  constructor
  · rw [ret,ret,mul_smul_comm,←mul_assoc,←mul_assoc,←evol_add,h₁]
  · rw [adv,adv,mul_neg,mul_smul_comm,←mul_assoc,←mul_assoc,←evol_add,h₂]

end UV.FixedShell

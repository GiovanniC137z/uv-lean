import UV.OpticalEndpointHopUniform
import UV.OpticalEndpointGapUniform

/-! Closure under products at the same exponential cost. This keeps the full angular reserve available even when arbitrarily many photon lines end on cuts. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open Hopping
open Gap

def Controlled (f:M.Path→ℝ) : Prop :=
  Measurable f ∧ (∀ p,0≤f p) ∧ ∀ (n:ℕ) (A D ε:ℝ),0<ε→
    MemLp (fun p=>f p^n*exp (M.ledger A D ε p)) 2 M.law

namespace Controlled
variable {M} {f g:M.Path→ℝ}

theorem below (a:M.Controlled f) (m:Measurable g) (h:∀ p,g p∈Icc 0 (f p)) :
    M.Controlled g := by
  refine ⟨m,fun p=>(h p).1,fun n A D ε he=>?_⟩
  refine (a.2.2 n A D ε he).mono
    (((m.pow_const n).mul (M.ledger_m A D ε).exp).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (h p).1 _) (exp_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (a.2.1 p) _) (exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h p).1 (h p).2 _) (exp_nonneg _)

theorem mul (a:M.Controlled f) (b:M.Controlled g) :
    M.Controlled (fun p=>f p*g p) := by
  have m:=a.1.mul b.1
  refine ⟨m,fun p=>mul_nonneg (a.2.1 p) (b.2.1 p),fun n A D ε he=>?_⟩
  apply (memLp_two_iff_integrable_sq
    (((m.pow_const n).mul (M.ledger_m A D ε).exp).aestronglyMeasurable)).mpr
  apply ((a.2.2 (n*2) A D ε he).integrable_mul (b.2.2 (n*2) A D ε he)).congr
  filter_upwards with p
  simp only [Pi.mul_apply,pow_mul,mul_pow]
  ring

theorem add (a:M.Controlled f) (b:M.Controlled g) :
    M.Controlled (fun p=>f p+g p) := by
  have m:=a.1.add b.1
  refine ⟨m,fun p=>add_nonneg (a.2.1 p) (b.2.1 p),fun n A D ε he=>?_⟩
  have k:=((a.2.2 n A D ε he).add (b.2.2 n A D ε he)).const_mul ((2:ℝ)^n)
  refine k.mono (((m.pow_const n).mul (M.ledger_m A D ε).exp).aestronglyMeasurable) ?_
  filter_upwards with p
  have u:=a.2.1 p
  have v:=b.2.1 p
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),←add_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  rcases le_total (f p) (g p) with e|e
  · refine (pow_le_pow_left₀ (add_nonneg u v) (show f p+g p≤2*g p by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ (add_nonneg u v) (show f p+g p≤2*f p by linarith) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem pow (a:M.Controlled f) (k:ℕ) : M.Controlled (fun p=>f p^k) := by
  refine ⟨a.1.pow_const _,fun p=>pow_nonneg (a.2.1 p) _,fun n A D ε he=>?_⟩
  simpa only [pow_mul] using a.2.2 (k*n) A D ε he

end Controlled

theorem const_control {c:ℝ} (h:0≤c) : M.Controlled (fun _=>c) := by
  refine ⟨measurable_const,fun _=>h,fun n A D ε he=>?_⟩
  simpa only [control,pow_zero,one_mul] using (M.control_two he A D 0).const_mul (c^n)

theorem size_control : M.Controlled M.size :=
  ⟨M.size_moving_m,M.size_nn,fun n A D _ he=>M.control_two he A D n⟩

theorem price_control (P:Power) : M.Controlled (M.price P) :=
  (M.const_control P.nn).mul (M.size_control.pow P.n)

end Model

end UV.OpticalMoment

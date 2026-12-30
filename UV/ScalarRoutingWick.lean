import UV.ScalarRoutingTail
import UV.RevisionOSWick
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Quadratic mixing probes in Euclidean plane coordinates.  Keep
the two pairings distinct through the mass identifications.  No value
is assigned to an isolated ultraviolet-divergent real part. -/
noncomputable section
namespace UV.ScalarRouting
open Matrix MeasureTheory
open scoped RealInnerProductSpace

abbrev Tensor := Matrix (Fin 4) (Fin 4) ℝ

def unit (q : Q) := ‖q‖⁻¹ • q
def P (q : Q) : Tensor := 1 - vecMulVec (unit q) (unit q)
def C (s : ℝ) (q : Q) := (‖q‖^2+s)⁻¹ • P q

theorem normalized {q : Q} (h : q≠0) : ‖unit q‖=1 := by
  simp [unit,norm_smul,norm_ne_zero_iff.mpr h]

theorem symmetric (q : Q) (s : ℝ) (i j : Fin 4) : C s q i j=C s q j i := by
  simp [C,P,Matrix.one_apply,vecMulVec_apply,eq_comm,mul_comm]

theorem wick {ι : Type*} (G : ι → ι → ℝ) (a b c d : ι) :
    (osWickMoment G 2 [a,b,c,d]-osWickMoment G 1 [a,b]*osWickMoment G 1 [c,d])/4 =
      (G a c*G b d + G a d*G b c)/4 := by
  simp [osWickMoment,List.zipIdx,List.eraseIdx]

/-- In the first pairing the second probe sees s,r, in the crossed
pairing r,s. The covariance is diagonal in mass. -/
def two_pairings (K : ℝ → ℝ → ℝ) (s r : ℝ) (p q : Q) :=
  ∑ i, ∑ j, K s r * (K s r*(C s q i j*C r (q+p) i j) +
    K r s*(C s q i j*C r (q+p) i j))/4

theorem contraction (K : ℝ → ℝ → ℝ) (s r : ℝ) (h : K r s=K s r) (p q : Q) :
    two_pairings K s r p q =
      |K s r|^2/2 * (C s q * C r (q+p)).trace := by
  simp only [two_pairings,h,sq_abs,trace,diag_apply,mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symmetric (q+p) r i j]
  ring

/-- Identity of the kernels tested with any common mass and momentum
weight. In particular it applies before removing a shared regulator. -/
theorem tested (K : ℝ → ℝ → ℝ) (h : ∀ s r,K r s=K s r)
    (W : ℝ → ℝ → Q → ℝ) (p : Q) (ρ : Measure ℝ) :
    (∫ s, ∫ r, (∫ q,W s r q*two_pairings K s r p q) ∂ρ ∂ρ) =
    1/2 * (∫ s, ∫ r, |K s r|^2*(∫ q,W s r q*(C s q*C r (q+p)).trace) ∂ρ ∂ρ) := by
  rw [←integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [←integral_const_mul]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [←integral_const_mul,←integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [contraction K s r (h s r)]
  ring

theorem transverse_trace {q k : Q} (h : q≠0) (g : k≠0) :
    (P q * P k).trace = 2 + ⟪unit q,unit k⟫^2 := by
  have hd (x y : Q) : x ⬝ᵥ y = ⟪x,y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    first | rfl | exact dotProduct_comm _ _
  simp only [P,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,
    vecMulVec_mul_vecMulVec,trace_sub,trace_one,trace_vecMulVec]
  norm_num
  rw [hd (unit q) (unit q),hd (unit k) (unit k)]
  simp only [real_inner_self_eq_norm_sq,normalized h,normalized g]
  rw [hd (unit q) (unit k)]
  ring

end UV.ScalarRouting

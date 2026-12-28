import UV.ZeroCollarJensen

/-! Convexity and monotone exponential comparison in the squared angular parameter follow from the actual differential equation. No common form domain at zero angular momentum is used. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x y a b t : ℝ} {B : Tower x} {C : Tower y}

theorem kernel_comparison (hx : 0≤x) (hxy : x≤y) (ht : 0≤t)
    (A : Tower x) (U : Tower y) (i : U.index) :
    U.kernel t i ≤ exp (-t*(y-x))*A.diagonal t (U.basis i) := by
  let W := U.mode i
  have hf := U.basis.orthonormal.norm_eq_one i
  have h := test_lower hx hxy W hf
  have hk := W.test zero_lt_one le_rfl hx (by simpa using hxy)
  apply le_trans _ (mul_le_mul_of_nonneg_left (jensen_test A hx ht hk hf) (exp_nonneg _))
  rw [←exp_add,Tower.kernel,exp_le_exp]
  exact (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht)).trans_eq (by ring)

theorem kernel_convex (hx : 0≤x) (hy : 0≤y) (ht : 0≤t)
    (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (A : Tower x) (U : Tower y) (W : Tower (a*x+b*y)) (i : W.index) :
    W.kernel t i ≤ a*A.diagonal t (W.basis i)+b*U.diagonal t (W.basis i) := by
  let V := W.mode i
  have hf := W.basis.orthonormal.norm_eq_one i
  have h₁ := V.test ha (by linarith) hx (le_add_of_nonneg_right (mul_nonneg hb.le hy))
  have h₂ := V.test hb (by linarith) hy (le_add_of_nonneg_left (mul_nonneg ha.le hx))
  have he := test_average hab h₁ h₂
  rw [V.own hf] at he
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (jensen_test A hx ht h₁ hf) ha.le)
    (mul_le_mul_of_nonneg_left (jensen_test U hy ht h₂ hf) hb.le))
  unfold Tower.kernel
  apply (congrArg (fun z => exp (-t*z)) he.symm).trans_le
  convert convexOn_exp.2 (mem_univ (-t*(∫ r in (0:ℝ)..1,quad x V.u V.g r)))
    (mem_univ (-t*(∫ r in (0:ℝ)..1,quad y V.u V.g r))) ha.le hb.le hab using 1
  simp only [smul_eq_mul]
  congr 1
  ring

theorem trace_comparison (hx : 0≤x) (hxy : x≤y) (ht : 0≤t)
    (hB : Summable (B.kernel t)) (hC : Summable (C.kernel t)) :
    C.trace t ≤ exp (-t*(y-x))*B.trace t := by
  apply le_of_tendsto hC.hasSum
  refine .of_forall fun s => ?_
  apply (Finset.sum_le_sum (fun i (_:i∈s) => kernel_comparison hx hxy ht B C i)).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (diagonal_sum B ht hB C.basis.orthonormal s) (exp_nonneg _)

theorem trace_convex (hx : 0≤x) (hy : 0≤y) (ht : 0≤t)
    (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (W : Tower (a*x+b*y)) (hB : Summable (B.kernel t)) (hC : Summable (C.kernel t))
    (hW : Summable (W.kernel t)) :
    W.trace t ≤ a*B.trace t+b*C.trace t := by
  apply le_of_tendsto hW.hasSum
  refine .of_forall fun s => ?_
  apply (Finset.sum_le_sum (fun i (_:i∈s) => kernel_convex hx hy ht ha hb hab B C W i)).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (diagonal_sum B ht hB W.basis.orthonormal s) ha.le)
    (mul_le_mul_of_nonneg_left (diagonal_sum C ht hC W.basis.orthonormal s) hb.le)

end UV.QuarticTrace
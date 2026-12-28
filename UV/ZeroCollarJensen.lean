import UV.ZeroCollarTest
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Test the actual heat spectrum on a unit vector and sum over any finite orthonormal system. Both the Jensen bound and the trace budget are derived from the spectral coefficients. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x t : ℝ} (B : Tower x)

def Tower.kernel (B : Tower x) (t : ℝ) (i : B.index) := exp (-t*B.rate i)

def Tower.trace (B : Tower x) (t : ℝ) := ∑' i,B.kernel t i

def Tower.diagonal (B : Tower x) (t : ℝ) (f : RealRadialL2) :=
  ∑' i,B.kernel t i*⟪B.basis i,f⟫_ℝ^2

theorem kernel_pos (i : B.index) : 0<B.kernel t i := exp_pos _

theorem trace_nn : 0≤B.trace t := tsum_nonneg fun _ => (kernel_pos B _).le

theorem mass_parseval {f : RealRadialL2} (hf : ‖f‖=1) :
    HasSum (fun i => ⟪B.basis i,f⟫_ℝ^2) 1 := by
  have h := B.basis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq,hf,one_pow] at h
  simpa only [real_inner_comm (B.basis _),sq] using h

theorem diagonal_summable (ht : 0≤t) {f : RealRadialL2} (hf : ‖f‖=1) :
    Summable (fun i => B.kernel t i*⟪B.basis i,f⟫_ℝ^2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (kernel_pos B i).le (sq_nonneg _))
    (fun i => mul_le_of_le_one_left (sq_nonneg _) ?_) (mass_parseval B hf).summable
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (B.positive i).le)

theorem jensen_test (hx : 0≤x) (ht : 0≤t) {u g : ℝ → ℝ} {f : RealRadialL2}
    (h : Trial x u g f) (hf : ‖f‖=1) :
    exp (-t*(∫ r in (0:ℝ)..1,quad x u g r)) ≤ B.diagonal t f := by
  obtain ⟨hi,hb⟩ := spectral_moment B hx h
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr ht))).trans
    (discrete_heat_jensen B.rate (fun i => ⟪B.basis i,f⟫_ℝ^2) ht (fun i => (B.positive i).le)
      (fun _ => sq_nonneg _) (mass_parseval B hf) hi)

theorem diagonal_sum (ht : 0≤t) (hB : Summable (B.kernel t))
    {ι : Type*} {v : ι → RealRadialL2} (hv : Orthonormal ℝ v) (s : Finset ι) :
    ∑ j∈s,B.diagonal t (v j) ≤ B.trace t := by
  let F := fun j i => B.kernel t i*⟪B.basis i,v j⟫_ℝ^2
  have hi (j : ι) : Summable (F j) := diagonal_summable B ht (hv.norm_eq_one j)
  have ha := hasSum_sum (s:=s) (fun j _ => (hi j).hasSum)
  change ∑ j∈s,∑' i,F j i ≤ ∑' i,B.kernel t i
  apply hasSum_le _ ha hB.hasSum
  intro i
  simp only [F,←Finset.mul_sum]
  apply mul_le_of_le_one_right (kernel_pos B i).le
  have he := hv.sum_inner_products_le (s:=s) (B.basis i)
  rw [B.basis.orthonormal.norm_eq_one,one_pow] at he
  simpa only [Real.norm_eq_abs,sq_abs,real_inner_comm (B.basis i)] using he

end UV.QuarticTrace
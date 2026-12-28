import UV.ZeroKuboVacWave
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Orthogonality of signed lattice characters with the physical cell measure. The two real quadratures are extracted only after the complex norm estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ} (hr : 0<R)

theorem box_int (R : ℝ) {E : Type} [NormedAddCommGroup E] {f : Spatial → E} (hf : Continuous f) :
    Integrable f (box R) := by
  have h : cube R ⊆ Metric.closedBall (0:Spatial) (side R+side R+side R) :=
    fun _ hx => by simpa using twoBand_torus_cell_norm hx
  exact (hf.continuousOn.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set h

include hr
theorem pair_integral (j k : Mode) :
    (∫ x,harmonic R j x * conj (harmonic R k x) ∂box R) =
      if j=k then (vol R:ℂ) else 0 := by
  by_cases h : j=k
  · subst k
    simp [Complex.mul_conj',harmonic_unit,integral_const,vol,Complex.real_smul]
  rw [if_neg h]
  let f x := harmonic R j x * conj (harmonic R k x)
  have hf : Continuous f := (harmonic_cont ..).mul (harmonic_cont ..).star
  have hp (x n) : f (x+wind R n)=f x := by simp only [f,harmonic_shift hr]
  obtain ⟨y,hy⟩ := separate hr h
  have he (x) : f (x+y)= -f x := by
    simp only [f,harmonic_add,map_mul]
    linear_combination (harmonic R j x * conj (harmonic R k x))*hy
  have hh := shift_integral hr f hf hp y
  simp_rw [he] at hh
  rw [integral_neg] at hh
  have h0 : (2:ℂ)*(∫ x,f x ∂box R)=0 := by linear_combination -hh
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

variable {I : Type} [Fintype I] (k : I → Mode) (hk : Function.Injective k)

def fourierSum (R : ℝ) (k : I → Mode) (b : I → ℂ) (x : Spatial) :=
  ∑ i,harmonic R (k i) x*b i

omit hr in
theorem fourier_cont (R : ℝ) (b : I → ℂ) : Continuous (fourierSum R k b) :=
  continuous_finset_sum _ fun _ _ => (harmonic_cont ..).mul continuous_const

omit hr in
theorem fourier_sq (R : ℝ) (b : I → ℂ) (x : Spatial) :
    ((‖fourierSum R k b x‖^2:ℝ):ℂ) =
      ∑ i,∑ j,harmonic R (k i) x * conj (harmonic R (k j) x)*(b i*conj (b j)) := by
  rw [Complex.ofReal_pow,←Complex.mul_conj',fourierSum,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

include hk
theorem parseval (b : I → ℂ) :
    (∫ x,‖fourierSum R k b x‖^2 ∂box R) = vol R * ∑ i,‖b i‖^2 := by
  classical
  let f (i j : I) (x : Spatial) :=
    harmonic R (k i) x * conj (harmonic R (k j) x)*(b i*conj (b j))
  have hi (i j) : Integrable (f i j) (box R) :=
    box_int R (((harmonic_cont ..).mul (harmonic_cont ..).star).mul continuous_const)
  have hj (i) : Integrable (fun x => ∑ j,f i j x) (box R) :=
    integrable_finset_sum _ fun j _ => hi i j
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  simp_rw [fourier_sq]
  rw [integral_finset_sum _ fun i _ => hj i]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ fun j _ => hi i j]
  simp only [f,integral_mul_const,pair_integral hr,hk.eq_iff]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl,Complex.mul_conj',Complex.ofReal_pow]
  · intro j _ h
    rw [if_neg (Ne.symm h),zero_mul]
  · simp

end UV.SlabPhoton.Vacuum

import UV.ParityAnalyticHeatFunctional

/-! Second mixed derivative of the heat trace of a square.
The independent Fourier modes are varied before setting the
background to zero. Both orders in the direct term are forced by
the square itself. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (τ : A →L[ℝ] ℝ) (ht : ∀ a b,τ (a*b)=τ (b*a))
  (D U V : A) (t : ℝ)
def cross (a b : A) := b*a+a*b
def source (x y : ℝ) := (-t) • ((D+x • U+y • V)*(D+x • U+y • V))
def response := deriv (thermal τ (source D U V t)) 0

omit [CompleteSpace A] in
theorem shift_derivative (x : ℝ) : HasDerivAt (fun y : ℝ => D+y • U) U x := by
  simpa using (((hasDerivAt_id' x).smul_const U).const_add D)

omit [CompleteSpace A] in
theorem square_right (x : ℝ) :
    HasDerivAt (source D U V t x) ((-t) • cross (D+x • U) V) 0 := by
  change HasDerivAt (fun y => source D U V t x y) _ _
  have h := shift_derivative (D+x • U) V 0
  simpa [source,cross] using (h.fun_mul h).const_smul (-t)

omit [CompleteSpace A] in
theorem square_left :
    HasDerivAt (fun x => source D U V t x 0) ((-t) • cross D U) 0 := by
  have h := shift_derivative D U 0
  simpa [source,cross] using (h.fun_mul h).const_smul (-t)

omit [CompleteSpace A] in
theorem direct_deriv :
    HasDerivAt (fun x : ℝ => (-t) • cross (D+x • U) V) ((-t) • cross U V) 0 := by
  have h := shift_derivative D U 0
  exact ((h.const_mul V).add (h.mul_const V)).const_smul (-t)

include ht in
theorem response_exact :
    let a := (-t) • (D*D)
    response τ D U V t= -t*τ (cross U V*evolve a)+
      t^2*τ (cross D V*insertion a a (cross D U)) := by
  intro a
  unfold response
  rw [(traced_second τ ht (square_right D U V t) (square_left D U V t)
    (direct_deriv D U V t)).deriv]
  simp only [source,zero_smul,add_zero,insertion_smul,smul_mul_assoc,mul_smul_comm,
    map_add,map_smul,smul_eq_mul,a]
  ring

def left_trace (u : A) : A →L[ℝ] ℝ :=
  τ.comp (ContinuousLinearMap.mul ℝ A u)

theorem response_integrand (a u v : A) :
    τ (u*insertion a a v)=∫ s in (0:ℝ)..1, τ (u*along a a v s) := by
  exact ((left_trace τ u).intervalIntegral_comp_comm
    ((along_cont a a v).intervalIntegrable ..)).symm

end UV.ParityFinish

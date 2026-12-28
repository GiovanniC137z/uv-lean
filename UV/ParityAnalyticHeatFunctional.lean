import UV.ParityAnalyticDuhamel

/-! Cyclicity removes the first heat position. The mixed derivative
still contains the direct quadratic contact and one integrated
ordered pair of first variations. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (τ : A →L[ℝ] ℝ) (ht : ∀ a b,τ (a*b)=τ (b*a))

theorem same_flow (a : A) (s : ℝ) : evolve ((1-s) • a)*evolve (s • a)=evolve a := by
  unfold evolve
  have hc : Commute ((1-s) • a) (s • a) := ((Commute.refl a).smul_left _).smul_right _
  rw [←NormedSpace.exp_add_of_commute hc,←add_smul,sub_add_cancel,one_smul]

include ht in
theorem trace_variation (a v : A) : τ (insertion a a v)=τ (v*evolve a) := by
  rw [insertion,←τ.intervalIntegral_comp_comm ((along_cont a a v).intervalIntegrable ..)]
  have he (s : ℝ) : τ (along a a v s)=τ (v*evolve a) := by
    rw [along,mul_assoc,ht, mul_assoc,same_flow]
  simp_rw [he]
  simp

include ht in
theorem traced_first {f : ℝ → A} {v : A} {x : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun y => τ (evolve (f y))) (τ (v*evolve (f x))) x := by
  rw [←trace_variation τ ht]
  exact τ.hasFDerivAt.comp_hasDerivAt x (evolve_derivative h)

def thermal (f : ℝ → ℝ → A) (x : ℝ) := deriv (fun y => τ (evolve (f x y))) 0

include ht in
theorem traced_second {f : ℝ → ℝ → A} {v : ℝ → A} {u c : A}
    (hy : ∀ x,HasDerivAt (f x) (v x) 0) (hx : HasDerivAt (fun x => f x 0) u 0)
    (hc : HasDerivAt v c 0) :
    HasDerivAt (thermal τ f)
      (τ (c*evolve (f 0 0)+v 0*insertion (f 0 0) (f 0 0) u)) 0 := by
  have he : thermal τ f=fun x => τ (v x*evolve (f x 0)) :=
    funext fun x => (traced_first τ ht (hy x)).deriv
  rw [he]
  exact τ.hasFDerivAt.comp_hasDerivAt 0 (hc.fun_mul (evolve_derivative hx))

end UV.ParityFinish

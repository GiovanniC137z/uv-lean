import UV.TraceIntervalComplex

/-! Separation of the classical boundary solution from a zero-boundary
variation. The Dirichlet fluctuation form is independent of both endpoints. -/
noncomputable section
namespace UV.TraceInterval
open MeasureTheory Set
open scoped Matrix

theorem fluctuation_split {L k:ℝ} (hL:0<L) (hk:0<k) (v:Endpoints) (f g:ℝ→ℝ)
    (hf:∀ y∈Icc (0:ℝ) L, HasDerivAt f (g y) y) (hg:ContinuousOn g (Icc (0:ℝ) L))
    (ha:f 0=0) (hb:f L=0) :
    (∫ y in (0:ℝ)..L,(slope L k v y+g y)^2+k^2*(mode L k v y+f y)^2)/(2*L) =
      (v ⬝ᵥ (hessian L k *ᵥ v))/2 + (∫ y in (0:ℝ)..L,g y^2+k^2*f y^2)/(2*L) := by
  let W (y:ℝ) := slope L k v y*g y + k^2*mode L k v y*f y
  let Q (y:ℝ) := g y^2+k^2*f y^2
  have cs : Continuous (slope L k v) := by unfold slope;fun_prop
  have cm : Continuous (mode L k v) := by unfold mode;fun_prop
  have cf : ContinuousOn f (Icc 0 L) := fun y h => (hf y h).continuousAt.continuousWithinAt
  have ic : IntervalIntegrable W volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact (cs.continuousOn.mul hg).add ((continuousOn_const.mul cm.continuousOn).mul cf)
  have iq : IntervalIntegrable Q volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact (hg.pow 2).add (continuousOn_const.mul (cf.pow 2))
  have iden : IntervalIntegrable (density L k v) volume 0 L := by
    apply Continuous.intervalIntegrable
    unfold density;fun_prop
  have z : (∫ y in (0:ℝ)..L,W y)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y=>slope L k v y*f y) _ ic,hb,ha]
    · simp
    intro y hy
    rw [uIcc_of_le hL.le] at hy
    convert (mode_equation L k v y).2.mul (hf y hy) using 1
    unfold W
    ring
  have split (y:ℝ) : (slope L k v y+g y)^2+k^2*(mode L k v y+f y)^2 =
      density L k v y + Q y + 2*W y := by unfold W Q density;ring
  simp_rw [split]
  rw [intervalIntegral.integral_add (iden.add iq) (ic.const_mul 2),
    intervalIntegral.integral_const_mul,z,mul_zero,add_zero,intervalIntegral.integral_add iden iq,
    add_div,←boundary_energy hL hk]
  rfl

end UV.TraceInterval

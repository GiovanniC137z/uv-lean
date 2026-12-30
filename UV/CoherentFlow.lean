import UV.CoherentSpace
import UV.CoherentBarrier

/-! Free heat evolution of a kicked ground state. Both the ground energy and the innovation variance are determined by the oscillator equation. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



open Complex (I)
def drift (w t : ℝ) := exp (-w*t)
def spread (w t : ℝ) := 1-drift w t ^ 2
def exponent (w : ℝ) (k : Space n) (t : ℝ) :=
  -energy w n * t - spread w t * ‖k‖^2/(4*w)
def evolved (w : ℝ) (k : Space n) (t : ℝ) (x : Space n) :=
  (exp (exponent w k t):ℂ) * state w (drift w t • k) x

theorem drift_d (w t : ℝ) : HasDerivAt (drift w) (-w*drift w t) t := by
  unfold drift
  simpa only [mul_one,mul_comm] using (((hasDerivAt_id' t).const_mul (-w)).exp)
theorem drift0 (w : ℝ) : drift w 0=1 := by simp [drift]
theorem drift_pos (w t : ℝ) : 0<drift w t := exp_pos _
theorem drift_lt (hw : 0<w) (ht : 0<T) : drift w T<1 :=
  exp_lt_one_iff.mpr (by nlinarith)
theorem spread_pos (hw : 0<w) (ht : 0<T) : 0<spread w T := by
  have hd := drift_lt hw ht
  have h := drift_pos w T
  unfold spread
  nlinarith
theorem spread_nn (hw : 0<w) (ht : 0≤T) : 0≤spread w T := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [spread,drift0]
  exact (spread_pos hw ht).le

theorem exponent_d (hw : 0<w) (k : Space n) (t : ℝ) : HasDerivAt (exponent w k)
    (-energy w n - ‖drift w t • k‖^2/2) t := by
  convert ((hasDerivAt_id' t).const_mul (-energy w n)).sub
    (((((drift_d w t).pow 2).const_sub 1).mul_const (‖k‖^2)).div_const (4*w)) using 1
  rw [norm_smul,Real.norm_eq_abs,mul_pow, sq_abs]
  norm_num
  field_simp
  ring

theorem time_d (hw : 0<w) (k x : Space n) (t : ℝ) :
    HasDerivAt (fun y => evolved w k y x)
      ((((-energy w n-‖drift w t • k‖^2/2:ℝ):ℂ)-w*⟪x,drift w t • k⟫*I)*
        evolved w k t x) t := by
  unfold evolved state
  simp_rw [real_inner_smul_right]
  have hd := (exponent_d hw k t).exp.ofReal_comp
  have hs := ((((drift_d w t).mul_const ⟪x,k⟫).ofReal_comp.mul_const I).const_add
    (((-w*‖x‖^2/2:ℝ):ℂ))).cexp
  convert hd.mul (hs.const_mul (normC w n:ℂ)) using 1
  push_cast
  ring

theorem time_spatial (hw : 0<w) (k x : Space n) (t : ℝ) :
    HasDerivAt (fun y => evolved w k y x)
      ((2:ℝ)⁻¹ • (∑ i, (exp (exponent w k t):ℂ) *
        ((J w (drift w t • k) x i 0^2-w)*state w (drift w t • k) x))
          - (w^2*‖x‖^2/2:ℝ) • evolved w k t x) t := by
  rw [←Finset.mul_sum,←Finset.sum_mul,J_sum]
  convert time_d hw k x t using 1
  simp only [Complex.real_smul,energy,evolved]
  push_cast
  ring

end UV.CoherentVisit

import UV.ContinueCollarEigenmode
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Sharp entrance barriers for the angular radial operator for an arbitrary
metric power d>1. Write z=r^d to keep the reciprocal powers explicit. -/

noncomputable section
open Real Set Filter
open scoped Topology
namespace UV.HeatLinkGround

def potential (d q r : ℝ) := d*(d-2)/(4*r^2) + q^2/(r^d)^2

def barrier (d q κ r : ℝ) := r^(d/2)*exp (-(q/(d-1))*(r/r^d)-κ*r*r^d)

def slope (d q κ r : ℝ) := d/(2*r) + q/r^d-κ*(d+1)*r^d

def residual (d q κ E r : ℝ) :=
  2*q*κ*(d+1)-E + 2*d*κ*(d+1)*(r^d/r) - κ^2*(d+1)^2*(r^d)^2

private theorem pow_grad (d : ℝ) {r : ℝ} (hr : 0<r) :
    HasDerivAt (fun x : ℝ => x^d) (d*r^d/r) r := by
  convert hasDerivAt_rpow_const (p := d) (Or.inl hr.ne') using 1
  rw [Real.rpow_sub hr,rpow_one]; ring

theorem barrier_gradient {d r : ℝ} (hd : 1<d) (q κ : ℝ) (hr : 0<r) :
    HasDerivAt (barrier d q κ) (slope d q κ r * barrier d q κ r) r := by
  have z := pow_grad d hr
  have hz := rpow_pos_of_pos hr d
  have h := (((hasDerivAt_id r).div z hz.ne').const_mul (-(q/(d-1)))).sub
    (((hasDerivAt_id r).const_mul κ).mul z)
  convert (pow_grad (d/2) hr).mul h.exp using 1
  simp only [id_eq,Pi.div_apply,Pi.sub_apply]
  unfold slope barrier
  generalize exp (-(q/(d-1))*(r/r^d)-κ*r*r^d) = w
  field_simp [hr.ne',hz.ne',sub_ne_zero.mpr hd.ne']
  ring

theorem barrier_laplacian {d r : ℝ} (hd : 1<d) (q κ E : ℝ) (hr : 0<r) :
    HasDerivAt (fun x => slope d q κ x*barrier d q κ x)
      ((potential d q r-E-residual d q κ E r)*barrier d q κ r) r := by
  have z := pow_grad d hr
  have hz := rpow_pos_of_pos hr d
  have s := (((hasDerivAt_const r d).div ((hasDerivAt_id r).const_mul 2) (by positivity)).add
    ((hasDerivAt_const r q).div z hz.ne')).sub (z.const_mul (κ*(d+1)))
  convert s.mul (barrier_gradient hd q κ hr) using 1
  simp only [id_eq,Pi.div_apply,Pi.add_apply,Pi.sub_apply]
  unfold slope potential residual
  field_simp [hr.ne',hz.ne']
  ring

theorem residual_tip {d : ℝ} (hd : 1<d) (q κ E : ℝ) :
    Tendsto (residual d q κ E) (𝓝[>] 0) (𝓝 (2*q*κ*(d+1)-E)) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have z := (continuous_rpow_const (zero_lt_one.trans hd).le).continuousAt.tendsto.comp hid
  have h := (continuous_rpow_const (sub_nonneg.mpr hd.le)).continuousAt.tendsto.comp hid
  have h₁ : Tendsto (fun r : ℝ => r^(d-1)) (𝓝[>] 0) (𝓝 0) := by simpa [zero_rpow (sub_ne_zero.mpr hd.ne')] using h
  have h₂ : Tendsto (fun r : ℝ => r^d) (𝓝[>] 0) (𝓝 0) := by simpa [zero_rpow (zero_lt_one.trans hd).ne'] using z
  have H := ((tendsto_const_nhds (x := 2*q*κ*(d+1)-E)).add (h₁.const_mul (2*d*κ*(d+1)))).sub
    ((h₂.pow 2).const_mul (κ^2*(d+1)^2))
  simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : r∈Ioi 0)
  simp only [residual,rpow_sub hr,rpow_one]

theorem potential_gap {d q : ℝ} (hd : 1<d) (hq : 0<q) (E : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < potential d q r-E := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun r : ℝ => r^(d-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_rpow (sub_ne_zero.mpr hd.ne')] using (continuous_rpow_const (sub_nonneg.mpr hd.le)).continuousAt.tendsto.comp hid
  have hz : Tendsto (fun r : ℝ => r^d) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_rpow (zero_lt_one.trans hd).ne'] using (continuous_rpow_const (zero_lt_one.trans hd).le).continuousAt.tendsto.comp hid
  have h := (((hp.pow 2).const_mul (d*(d-2)/4)).add_const (q^2)).sub ((hz.pow 2).const_mul E)
  simp at h
  filter_upwards [self_mem_nhdsWithin,h.eventually_const_lt (sq_pos_of_pos hq)] with r (hr : r∈Ioi 0) h'
  change 0<r at hr
  have hzr := rpow_pos_of_pos hr d
  rw [Real.rpow_sub hr,rpow_one] at h'
  apply pos_of_mul_pos_left (b := (r^d)^2) _ (sq_nonneg _)
  convert h' using 1
  unfold potential
  field_simp [hr.ne',hzr.ne']

end UV.HeatLinkGround

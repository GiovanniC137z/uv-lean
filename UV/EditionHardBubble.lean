import UV.EditionHardAngular
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Taylor expansion in X = q² of the single reference bubble. The
coordinates a and b are the squares of the axial and transverse
components of the Euclidean momentum on the same sector plane. -/
noncomputable section
namespace UV.EditionHard
open MeasureTheory Set Filter Real
open scoped Topology

def denom (d a X : ℝ) := (d+X/4)^2-X*a
def bubble (d a b X : ℝ) := (-4*(d-X/4-2*b))/denom d a X
def first (d a b : ℝ) := (1 - (d/2-a)*bubble d a b 0)/d^2

set_option maxHeartbeats 700000 in
theorem bubble_second {d : ℝ} (hd : 0<d) (a b : ℝ) :
    Tendsto (fun X => (bubble d a b X - bubble d a b 0 - X*first d a b)/X^2)
      (𝓝[≠] 0) (𝓝 (second d a b)) := by
  let c := -((d/2-a)*first d a b + bubble d a b 0/16)
  have hden : denom d a 0 ≠ 0 := by simp [denom,hd.ne']
  have eq : second d a b = c / denom d a 0 := by
    unfold c first bubble denom second
    field_simp
    ring
  rw [eq]
  have h : ContinuousAt (denom d a) 0 := by unfold denom; fun_prop
  have hlim : ContinuousAt (fun X => (c-X*first d a b/16)/denom d a X) 0 :=
    (by fun_prop : ContinuousAt (fun X => c-X*first d a b/16) (0:ℝ)).div h hden
  have ht := hlim.tendsto
  simp only [zero_mul,zero_div,sub_zero] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (h.eventually_ne hden)] with X hx hy
  change X ≠ 0 at hx
  have hh : 0 < d^2 := by positivity
  dsimp only [c,first,bubble]
  rw [show denom d a 0=d^2 by simp [denom]]
  field_simp
  unfold denom
  ring

private def primitive (U x : ℝ) :=
  (-3*U^4/(U+x)^5-10*U^3/(U+x)^4+5*U^2/(U+x)^3+40/(U+x))/120

set_option maxHeartbeats 650000 in
private theorem prim {U x : ℝ} (hu : 0<U) (hx : 0≤x) :
    HasDerivAt (primitive U) (x*averaged U x) x := by
  have d := (hasDerivAt_id' x).const_add U
  have dm (n : ℕ) (c : ℝ) := (hasDerivAt_const x c).div (d.pow n) (by dsimp; positivity)
  convert ((((dm 5 (-3*U^4)).sub (dm 4 (10*U^3))).add (dm 3 (5*U^2))).add
    ((hasDerivAt_const x (40:ℝ)).div d (by positivity))).div_const 120 using 1
  norm_num [averaged]
  field_simp
  ring

theorem radial_integral {U : ℝ} (hu : 0<U) :
    (∫ x in Ioi (0:ℝ), x * averaged U x) = -4/(15*U) := by
  have ht : Tendsto (fun x : ℝ => U+x) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have hl : Tendsto (primitive U) atTop (𝓝 0) := by
    have hv (n : ℕ) (hn : n ≠ 0) (c : ℝ) := ((tendsto_pow_atTop hn).comp ht).const_div_atTop c
    simpa only [zero_add,sub_zero,zero_div,Function.comp_def,primitive] using
      ((((hv 5 (by decide) (-3*U^4)).sub (hv 4 (by decide) (10*U^3))).add
        (hv 3 (by decide) (5*U^2))).add (ht.const_div_atTop 40)).div_const 120
  rw [integral_Ioi_of_hasDerivAt_of_nonpos' (fun x hx => prim hu hx) _ hl]
  · simp only [primitive,add_zero]
    field_simp
    ring
  · intro x hx
    have hx' : 0<x := hx
    exact mul_nonpos_of_nonneg_of_nonpos hx'.le (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))

theorem exit_integral :
    (∫ v in Ioi (1:ℝ), 2/v^3 * (v/(1+v))) = 2*(1-log 2) := by
  let F := fun v : ℝ => 2*log (1+1/v)-2/v
  have hd : ∀ v ∈ Ici (1:ℝ), HasDerivAt F (2/v^3 * (v/(1+v))) v := by
    intro v hv
    have hp : 0<v := lt_of_lt_of_le zero_lt_one hv
    have h := hasDerivAt_id' v
    convert (((((hasDerivAt_const v (1:ℝ)).div h hp.ne').const_add 1).log (by dsimp; positivity)).const_mul 2).sub
      ((hasDerivAt_const v (2:ℝ)).div h hp.ne') using 1
    dsimp
    field_simp
    ring
  have hl : Tendsto F atTop (𝓝 0) := by
    have ht := ((tendsto_id.const_div_atTop (1:ℝ)).const_add 1).log (by norm_num)
    simpa [F] using (ht.const_mul 2).sub (tendsto_id.const_div_atTop (2:ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd _ hl]
  · norm_num [F]
    ring
  · intro v hv
    have hp : 0<v := zero_lt_one.trans hv
    positivity

end UV.EditionHard

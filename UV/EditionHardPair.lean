import UV.EditionHardStrip

/-! Identify the integrated derivative directly from the subtracted
reference bubbles. Weight the radial Jacobian and the exit density
inside the integrand and preserve the signed pairing. -/
noncomputable section
namespace UV.EditionHard
open MeasureTheory Set Real Filter UV.HeatMaxwell
open scoped Topology

def subtracted (d a b X : ℝ) :=
  if X=0 then first d a b else (bubble d a b X - bubble d a b 0)/X

theorem subtracted_slope {d : ℝ} (hd : 0<d) (a b : ℝ) :
    HasDerivAt (subtracted d a b) (second d a b) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (bubble_second hd a b).congr'
  filter_upwards [self_mem_nhdsWithin] with X hx
  change X ≠ 0 at hx
  simp only [zero_add,subtracted,hx,if_false,ite_true,smul_eq_mul]
  field_simp

abbrev Input := ℝ × ℝ × HeatUnitSphere
def law : Measure Input :=
  (volume.restrict (Ioi 1)).prod ((volume.restrict (Ioi 0)).prod ((volume : Measure UV.ScalarMomentum).toSphere))

def ref (U x : ℝ) (n : HeatUnitSphere) (X : ℝ) :=
  subtracted (U+x) ((√x*n.1 1)^2) ((√x*n.1 2)^2) X

def coeff (U x : ℝ) (n : HeatUnitSphere) :=
  second (U+x) ((√x*n.1 1)^2) ((√x*n.1 2)^2)

def weightedPair (i : Input) (X : ℝ) :=
  let t := max i.1 1
  let x := max i.2.1 0
  2/t^3 * (x * ((ref 1 x i.2.2 X - ref (1+t) x i.2.2 X)/(2*π^2)))

theorem pair_derivative (t x : ℝ) (n : HeatUnitSphere) :
    let v := max t 1
    let y := max x 0
    HasDerivAt (weightedPair (t,x,n))
      (2/v^3 * (y * ((coeff 1 y n - coeff (1+v) y n)/(2*π^2)))) 0 := by
  intro v y
  have hv : 0<v := zero_lt_one.trans_le (le_max_right _ _)
  have hy : 0≤y := le_max_right _ _
  exact ((((subtracted_slope (show 0<1+y by positivity) _ _).sub
    (subtracted_slope (show 0<1+v+y by positivity) _ _)).div_const
    (2*π^2)).const_mul y).const_mul _

private theorem ac {x U : ℝ} (hx : 0≤x) (hu : 0<U) :
    Integrable (coeff U x) ((volume : Measure UV.ScalarMomentum).toSphere) := by
  by_contra h
  have he := mean hx hu
  change (∫ n, coeff U x n ∂((volume : Measure UV.ScalarMomentum).toSphere)) = _ at he
  rw [integral_undef h] at he
  have hn : averaged U x < 0 := by
    unfold averaged
    exact div_neg_of_neg_of_pos (by exact neg_lt_zero.mpr (by positivity)) (by positivity)
  exact (mul_neg_of_pos_of_neg (by positivity : 0<2*π^2) hn).ne he.symm

private theorem rad {U : ℝ} (hu : 0<U) :
    IntegrableOn (fun x => x * angular U x) (Ioi 0) := by
  by_contra h
  have he := (single_value hu).trans (radial_integral hu)
  rw [single,integral_undef h] at he
  exact (div_neg_of_neg_of_pos (by norm_num : (-4:ℝ)<0)
    (by positivity : 0<15*U)).ne he.symm

theorem integrate_pair (hi : Integrable (fun i => deriv (weightedPair i) 0) law) :
    (∫ i, deriv (weightedPair i) 0 ∂law) =
    ∫ t in Ioi (1:ℝ), 2/t^3 * (single 1 - single (1+t)) := by
  rw [law] at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hi.prod_right_ae] with t ht it
  have ht' : 0<t := zero_lt_one.trans ht
  have hu : 0<1+t := by positivity
  rw [integral_prod _ it,single,single,←integral_sub (rad zero_lt_one) (rad hu),
    ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' := (mem_Ioi.mp hx).le
  simp_rw [fun n => (pair_derivative t x n).deriv,max_eq_left (mem_Ioi.mp ht).le,max_eq_left hx']
  rw [integral_const_mul,integral_const_mul,integral_div,integral_sub (ac hx' zero_lt_one) (ac hx' hu)]
  unfold angular coeff
  ring

theorem paired_slope (Λ J : Input → ℝ → ℝ) (R : Input → ℝ) (F : ℝ → ℝ)
    (hl : ∀ i, DifferentiableAt ℝ (Λ i) 0) (hj : ∀ i, DifferentiableAt ℝ (J i) 0)
    (hF : ∀ᶠ X in 𝓝 (0:ℝ), 16*π^2*F X =
      ∫ i, rooted (Λ i) (weightedPair i) (J i) (R i) X ∂law)
    (hJ : ∀ᶠ X in 𝓝 (0:ℝ), (∫ i, J i X ∂law) = 0)
    (hi : Dominated law (fun i => rooted (Λ i) (weightedPair i) (J i) (R i)))
    (hiJ : Dominated law J) (hiB : Integrable (fun i => deriv (weightedPair i) 0) law) :
    -(16*π^2*deriv F 0) = 8/15*(1-log 2) + (16*π^2*F 0)/(248+2) :=
  strip_slope law Λ weightedPair J R F hl (fun i =>
    (pair_derivative i.1 i.2.1 i.2.2).differentiableAt) hj hF hJ hi hiJ hiB (integrate_pair hiB)

end UV.EditionHard

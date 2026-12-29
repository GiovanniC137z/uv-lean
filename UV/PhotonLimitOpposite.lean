import UV.PhotonLimitTape

/-! Opposite source tilts bound a fourth moment without a volume-dependent normalization. The finite approximation need only have a sufficiently small mean. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ} (h:BoundedLog V) (d:Curvature V δ) (u:Cube n)


include h
theorem tangent (t:ℝ):Z V u 0+t*moment V u 1 0≤Z V u t:=by
  rw [Z,Z,SlabPhoton.moment,←integral_const_mul,←integral_add (light_int (tilt_light h u 0))
    ((inserted_int h u 1 0).const_mul _)]
  apply integral_mono ((light_int (tilt_light h u 0)).add ((inserted_int h u 1 0).const_mul _))
    (light_int (tilt_light h u _))
  intro x
  simp only [Pi.add_apply,inserted,tilt,exponent,pow_one,zero_mul,add_zero]
  rw [Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*probe u x))
    (Real.exp_pos (V x-quad x/2)).le]

theorem step_lower (p:8*|moment V u 1 0|≤Z V u 0) {t:ℝ} (a:|t|≤4):
    Z V u 0/2≤Z V u t:=by
  have q:|t*moment V u 1 0|≤4*|moment V u 1 0|:=by
    rw [abs_mul];gcongr
  exact le_trans (by linarith [abs_le.mp q]) (tangent h u t)

def risk (δ M:ℝ):=4*exp (16*M/(1-δ))

include d in
theorem double (e:δ<1) (p:8*|moment V u 1 0|≤Z V u 0):
    Z V u 4+Z V u (-4)≤risk δ (quad u)*Z V u 0:=by
  have z:=Z_pos h u 0
  have x:=step_lower h u p (show |(4:ℝ)|≤4 by norm_num)
  have y:=step_lower h u p (show |(-4:ℝ)|≤4 by norm_num)
  have a:=tilt_upper h d u 4 e
  unfold twoTilts comparison freePrice at a
  norm_num at a
  unfold risk
  apply le_of_mul_le_mul_right _ z
  nlinarith only [a,mul_le_mul_of_nonneg_left y (Z_pos h u 4).le,
    mul_le_mul_of_nonneg_right x (Z_pos h u (-4)).le]

include d in
theorem clip_four (e:δ<1) (p:8*|moment V u 1 0|≤Z V u 0)
    {f:ℝ→ℝ} (b:∀ x,‖f x‖≤x^4):
    (∫ x,f (probe u x)*tilt V u 0 x)≤risk δ (quad u)*Z V u 0:=by
  have g (x:Cube n): ‖f (probe u x)*tilt V u 0 x‖≤tilt V u 4 x+tilt V u (-4) x:=by
    have a:=tilt_dom u V 4 (t:=0) (s:=4) (by norm_num) x
    refine le_trans ?_ a
    rw [inserted,norm_mul,norm_mul,norm_pow,Real.norm_eq_abs (probe u x),show |probe u x|^4=
        (probe u x)^4 by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]]
    exact mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)
  refine le_trans ?_ (double h d u e p)
  simpa only [Z,Pi.add_apply,integral_add (light_int (tilt_light h u 4)) (light_int (tilt_light h u (-4)))]
    using (le_abs_self (∫ x,f (probe u x)*tilt V u 0 x)).trans
      ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_of_norm_le
        ((light_int (tilt_light h u 4)).add (light_int (tilt_light h u (-4)))) (ae_of_all _ g)))


end UV.PhotonLimit

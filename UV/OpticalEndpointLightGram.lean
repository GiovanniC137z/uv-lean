import UV.OpticalEndpointLightScalar

/-! Factor the relative perturbation through the measured-field map from the real white coordinates. Only scalar measurability and an integral bound on the diagonal are needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}

structure Coil (X:Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (P:Measure Ω) where
  K:Ω→X
  test:∀ x:X,Measurable fun w=>inner ℝ (K w) x
  diagonal:Integrable (fun w=>‖K w‖^2) P
namespace Coil
variable (C:Coil X P)
def testFn (x:X) (w:Ω):=inner ℝ (C.K w) x
theorem estimate (x:X) (w:Ω):‖C.testFn x w‖^2≤‖C.K w‖^2*‖x‖^2:=by
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) _
theorem int (x:X):Integrable (fun w=>‖C.testFn x w‖^2) P:=by
  apply Integrable.mono' (C.diagonal.mul_const (‖x‖^2))
    (((C.test x).norm.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact C.estimate x w
theorem mem (x:X):MemLp (C.testFn x) 2 P:=
  (memLp_two_iff_integrable_sq_norm (C.test x).aestronglyMeasurable).mpr (C.int x)
def Y (x:X):Lp ℝ 2 P:=(C.mem x).toLp _
theorem sound (x:X):∀ᵐ w ∂P,C.Y x w=C.testFn x w:=(C.mem x).coeFn_toLp
theorem bill (x:X):‖C.Y x‖^2=∫ w,‖C.testFn x w‖^2 ∂P:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [C.sound x] with w a
  rw [a,real_inner_self_eq_norm_sq]

def cost:=∫ w,‖C.K w‖^2 ∂P
theorem price (x:X):‖C.Y x‖≤√C.cost*‖x‖:=by
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),C.bill,mul_pow,sq_sqrt
    (show 0≤C.cost from integral_nonneg fun _=>sq_nonneg _),cost,←integral_mul_const]
  exact integral_mono (C.int x) (C.diagonal.mul_const _) (C.estimate x)

def readout:X→L[ℝ] Lp ℝ 2 P:=by
  let A:X→ₗ[ℝ] Lp ℝ 2 P:={
    toFun:=C.Y
    map_add':=by
      intro x y
      apply Lp.ext
      filter_upwards [C.sound x,C.sound y,C.sound (x+y),Lp.coeFn_add (C.Y x) (C.Y y)] with w h k a b
      rw [a,b,Pi.add_apply,h,k,testFn,inner_add_right];rfl
    map_smul':=by
      intro c x
      apply Lp.ext
      filter_upwards [C.sound x,C.sound (c • x),Lp.coeFn_smul c (C.Y x)] with w h a b
      rw [a,RingHom.id_apply,b,Pi.smul_apply,h,testFn,real_inner_smul_right];rfl }
  exact A.mkContinuous (√C.cost) (C.price)

variable [CompleteSpace X]
def relative:X→L[ℝ] X:=(ContinuousLinearMap.adjoint C.readout).comp C.readout
theorem quadratic (x:X):inner ℝ (C.relative x) x=∫ w,‖C.testFn x w‖^2 ∂P:=by
  rw [relative,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]
  exact C.bill x
end Coil


end UV.RadialLight

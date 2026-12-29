import UV.OpticalEndpointLightCoupled

/-! The double commutator force is multiplication by the exact analytic radial stiffness. The absolutely continuous radial marginal excludes every stiffness eigenstate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Free
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable [IsProbabilityMeasure P] (F:Free V P) (D:Other P)
open UV.RadialPhoton
variable (R:Depth P) (e k:ℝ) (p:0<k)

theorem force_at (v:State P):∀ᵐ w ∂P,
    (F.coupled D R e k p).forceMap v w=(radialStiffness e k (R.r w):ℂ)*v w:=by
  let L:=R.probe e k p
  change ∀ᵐ w ∂P,((k:ℂ) • ((k:ℂ) • v+(4:ℂ) •
    (ContinuousLinearMap.adjoint L.op) (L.op v))) w=_
  rw [L.self]
  filter_upwards [Lp.coeFn_smul (k:ℂ) ((k:ℂ) • v+(4:ℂ) • L.op (L.op v)),
    Lp.coeFn_add ((k:ℂ) • v) ((4:ℂ) • L.op (L.op v)),Lp.coeFn_smul (k:ℂ) v,
    Lp.coeFn_smul (4:ℂ) (L.op (L.op v)),L.op_at v,L.op_at (L.op v)] with w a b c d f g
  rw [a,Pi.smul_apply,b,Pi.add_apply,c,d,Pi.smul_apply,Pi.smul_apply,g,f,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,←mul_assoc (L.G w:ℂ),←sq,←Complex.ofReal_pow,
    show L.G w=gain (R.r w) e k from rfl,gain_sq _ _ p,radialStiffness]
  push_cast
  ring

theorem stiffness (z:e≠0) (a:P.map R.r ≪ volume):(F.coupled D R e k p).continuous_stiffness:=by
  intro s v h
  have t:∀ᵐ r ∂P.map R.r,radialStiffness e k r≠s:=
    ae_iff.mpr (by simpa using radial_stiffness_level_null z p (P.map R.r) a s)
  apply Lp.ext
  have g:=F.force_at D R e k p v
  rw [h] at g
  filter_upwards [g,ae_of_ae_map R.meas.aemeasurable t,Lp.coeFn_zero ℂ 2 P,
    Lp.coeFn_smul (s:ℂ) v] with w i j b c
  rw [b,Pi.zero_apply]
  rw [c,Pi.smul_apply,smul_eq_mul] at i
  exact (mul_eq_zero.mp (by rw [sub_mul,i,sub_self] :
    ((s:ℂ)-(radialStiffness e k (R.r w):ℂ))*v w=0)).resolve_left
      (sub_ne_zero.mpr (fun m=>j (Complex.ofReal_inj.mp m.symm)))

end Free

end UV.RadialLight

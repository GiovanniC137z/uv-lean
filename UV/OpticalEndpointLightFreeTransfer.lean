import UV.OpticalEndpointLightFreeLevels

/-! The joint free heat is a positive scalar times the product of the radial and photon heat. Deriving this in the common Hilbert basis supplies free modulus contraction from the two separate hypotheses. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Product
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
open UV.ThermalPair Transfer
variable {A B:Type} [IsProbabilityMeasure P]
variable (U:Product A B P)


def form:Heat (OccupationHilbert (A × B)) P where
  J:=U.J
  bounded:=U.bounded
  inj:=U.inj
  total:=U.total
  comp:=U.comp
  unit:=U.w U.ref
  ground:=(U.value _).trans U.unit
  at_floor:=by
    classical
    rw [w,lp.norm_single (by norm_num),Complex.norm_real,E,U.zero,add_zero,sqrt_one,norm_one]
  spectrum:=⟨A × B,U.b,U.w,U.E,U.value,U.level,U.lowest⟩

theorem split (x:State P) (t:ℝ):flow U.b x U.E t=
    (exp (-|t|):ℂ) • flow U.b (flow U.b x (fun i=>U.k i.2) t) (fun i=>U.r i.1) t:=by
  apply U.b.repr.injective
  refine lp.ext <| funext fun i=>?_
  rw [U.b.repr_apply_apply,U.b.repr_apply_apply,inner_smul_right,flow_at,flow_at,flow_at,
    damping,damping,damping,max_eq_right (U.pos _).le,max_eq_right (U.radial _),
    max_eq_right (U.photon _),←mul_assoc,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,
    ←exp_add,←exp_add]
  unfold E
  ring_nf

theorem positive:Preserves U.form.spectrum:=by
  intro t a x h
  let v:=flow U.b x (fun i=>U.k i.2) t
  let z:=flow U.b v (fun i=>U.r i.1) t
  change ∀ᵐ w ∂P,0≤(flow U.b x U.E t w).re
  rw [U.split x t]
  filter_upwards [U.heatR t a v (U.heatK t a x h),Lp.coeFn_smul (exp (-|t|):ℂ) z] with w m b
  rw [b,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  exact mul_nonneg (exp_pos _).le m

end Product

end UV.RadialLight

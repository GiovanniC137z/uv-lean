import UV.OpticalEndpointLightProduct

/-! The range of the shifted form embedding contains the two-factor spectral basis. Both the embedding and the eigenvalue equation are explicit. -/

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


theorem entry (x:OccupationHilbert (A × B)) (i:A × B):
    ⟪U.b i,U.J x⟫=U.scale i*x i:=by
  rw [←U.b.repr_apply_apply]
  change U.b.repr (U.b.repr.symm (occupationDiagonal U.scale zero_le_one U.scale_le x)) i=_
  rw [LinearIsometryEquiv.apply_symm_apply,occupationDiagonal_apply]

theorem inj:Function.Injective U.J:=by
  intro x y h
  apply lp.ext
  funext i
  have e:=U.entry x i
  rw [h,U.entry] at e
  exact mul_left_cancel₀ (show U.scale i≠0 from Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (sqrt_pos_of_pos (U.pos i)).ne')) e.symm

open scoped Classical in
def w (i:A × B):OccupationHilbert (A × B):=lp.single 2 i (√(U.E i):ℂ)

theorem value (i:A × B):U.J (U.w i)=U.b i:=by
  classical
  apply U.b.repr.injective
  refine lp.ext <| funext fun j=>?_
  rw [U.b.repr_apply_apply,U.entry,U.b.repr_self]
  by_cases p:j=i
  · subst j
    rw [w,lp.single_apply_self,lp.single_apply_self,scale,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos (U.pos i)).ne')]
  rw [w,lp.single_apply_ne _ _ _ p,lp.single_apply_ne _ _ _ p,mul_zero]

theorem total:DenseRange U.J:=by
  refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr U.b.dense_span).mono ?_
  change Submodule.span ℂ (range U.b)≤LinearMap.range U.J.toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨U.w i,U.value i⟩

theorem level (i:A × B):Resolution.Level U.J (U.E i) (U.w i):=by
  classical
  intro x
  rw [U.value,←inner_conj_symm (U.J x) (U.b i),U.entry,w,lp.inner_single_right,RCLike.inner_apply,
    map_mul,scale,Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul]
  have m:=U.pos i
  have t:U.E i*(√(U.E i))⁻¹=√(U.E i):=by
    rw [←div_eq_mul_inv,div_eq_iff (sqrt_pos_of_pos m).ne',mul_self_sqrt m.le]
  rw [t]

end Product

end UV.RadialLight

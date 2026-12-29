import UV.OpticalEndpointFormPolynomials

/-! Varying a single photon coordinate defines a bounded linear map into the full Gaussian L² space. This permits replacement of one Hermite factor at a time. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.RootMagnetic UV.SlabPhoton ProbabilityTheory
namespace Band
namespace Oscillator
variable {I:Type} [DecidableEq I]

open Function
variable {s:Finset I} {i:I} (hi:i∈s) (u:I→One)

include hi in
theorem separate (z:One):
    ⇑(tensor s (update u i z)) =ᵐ[white I] fun x=>
      (∏ j∈s.erase i,u j (x j))*z (x i):=by
  filter_upwards [tensor_ae s (update u i z)] with x e
  rw [e,←Finset.prod_erase_mul _ _ hi,update_self]
  exact congrArg (· * z (x i)) (Finset.prod_congr rfl fun j hj=>by
    rw [update_of_ne (Finset.ne_of_mem_erase hj)])

def column (hi:i∈s) (u:I→One):One→ₗ[ℂ] Field I where
  toFun z:=tensor s (update u i z)
  map_add' z w:=by
    apply Lp.ext
    filter_upwards [separate hi u z,separate hi u w,separate hi u (z+w),
      coordinate i (Lp.coeFn_add z w),
      Lp.coeFn_add (tensor s (update u i z)) (tensor s (update u i w))] with x a b c d f
    rw [c,f,Pi.add_apply,a,b,d,Pi.add_apply,mul_add]
  map_smul' c z:=by
    apply Lp.ext
    filter_upwards [separate hi u z,separate hi u (c • z),coordinate i (Lp.coeFn_smul c z),
      Lp.coeFn_smul c (tensor s (update u i z))] with x a b d f
    rw [RingHom.id_apply,b,f,Pi.smul_apply,a,d,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem column_size (z:One):‖column hi u z‖≤‖tensor (s.erase i) u‖*‖z‖:=by
  have e:⟪column hi u z,column hi u z⟫=⟪tensor (s.erase i) u,tensor (s.erase i) u⟫*⟪z,z⟫:=by
    change ⟪tensor s _,tensor s _⟫=_
    rw [tensor_pair,tensor_pair,←Finset.prod_erase_mul _ _ hi,update_self]
    exact congrArg (· * ⟪z,z⟫) (Finset.prod_congr rfl fun j hj=>by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  have g:=congrArg norm e
  simp only [norm_mul,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),←mul_pow] at g
  exact le_of_sq_le_sq g.le (by positivity)

def changeSlot (hi:i∈s) (u:I→One):One→L[ℂ] Field I:=
  (column hi u).mkContinuous _ (column_size hi u)

end Oscillator
end Band

end UV.WilsonForm

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import UV.NeutralTipTimeLaw

/-! Differentiation in hopping on the vacuum column of a semibounded
form sum. Work with a shifted resolvent so that the unperturbed dynamics
may have continuous spectrum and arbitrarily large energies. -/
noncomputable section
namespace UV.SeamResummed
open Filter Set Real MeasureTheory
open scoped Topology ComplexInnerProductSpace

private abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- The shifted heat multiplier in the inverse-energy coordinate x.
For positive x and T it is exp(-T/x), with the high-energy limit zero. -/
def inverseHeat (T x : ℝ) : ℝ := expNegInvGlue (x/T)

private theorem heat_diff (T : ℝ) : Differentiable ℝ (inverseHeat T) :=
  ((expNegInvGlue.contDiff (n:=1)).differentiable le_rfl).comp (differentiable_id.div_const T)

private theorem slope_cont {f : ℝ → ℝ} (h : Differentiable ℝ f) (a : ℝ) : Continuous (dslope f a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x a with rfl | hn
  · exact continuousAt_dslope_same.mpr (h _)
  · exact (continuousAt_dslope_of_ne hn).mpr (h x).continuousAt

omit [Nontrivial H] in
private theorem split_column (R : Op H) (sa : IsSelfAdjoint R) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (a : ℝ) (v : H) :
    cfc f R v - f a • v = cfc (dslope f a) R (R v - a • v) := by
  have hs := slope_cont hf a
  have funEq : (fun x => f x - f a) = fun x => dslope f a x*(x-a) := by
    funext x
    simpa only [smul_eq_mul,mul_comm (x-a)] using (sub_smul_dslope f a x).symm
  have opEq := congrArg (fun g : ℝ → ℝ => cfc g R) funEq
  dsimp only at opEq
  rw [cfc_sub f (fun _ => f a) R hf.continuous.continuousOn continuousOn_const,
    cfc_mul (dslope f a) (fun x => x-a) R hs.continuousOn (continuous_id.sub continuous_const).continuousOn,
    cfc_sub (fun x => x) (fun _ => a) R continuousOn_id continuousOn_const,cfc_id' ℝ R sa,
    cfc_const (f a) R sa,cfc_const a R sa] at opEq
  simpa only [ContinuousLinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply] using congrArg (fun A : Op H => A v) opEq

/-- If v is an eigenvector at zero hopping, differentiating the heat
on v needs only the derivative of the resolvent on this one vector. -/
theorem vacuum_heat_column_derivative (R : ℝ → Op H) (sa : ∀ᶠ g in 𝓝 0, IsSelfAdjoint (R g))
    (hc : ContinuousAt R 0) (T a : ℝ) (v b : H) (eigen : R 0 v=a • v)
    (col : HasDerivAt (fun g => R g v) b 0) :
    HasDerivAt (fun g => cfc (inverseHeat T) (R g) v) (cfc (dslope (inverseHeat T) a) (R 0) b) 0 := by
  let f := inverseHeat T
  let F := fun g => cfc (dslope f a) (R g)
  have major : ∀ᶠ g in 𝓝 0, ‖R g‖ < ‖R 0‖+1 :=
    hc.norm.tendsto.eventually_lt_const (by linarith)
  have spec := major.mono (fun g hg => (spectrum.subset_closedBall_norm (𝕜:=ℝ) (R g)).trans (Metric.closedBall_subset_closedBall hg.le))
  have contF : ContinuousAt F 0 := hc.cfc (isCompact_closedBall ..) _ spec sa (slope_cont (heat_diff T) a).continuousOn
  have zero : cfc f (R 0) v=f a • v := sub_eq_zero.mp (by rw [split_column _ sa.self_of_nhds (heat_diff T),eigen,sub_self,map_zero])
  apply hasDerivAt_iff_tendsto_slope.mpr
  have joint : Continuous (fun z : Op H × H => z.1 z.2) := by fun_prop
  apply (joint.continuousAt.tendsto.comp ((contF.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp col))).congr'
  filter_upwards [sa.filter_mono nhdsWithin_le_nhds] with g hg
  simp only [Function.comp_apply,slope_def_module,sub_zero]
  change F g (g⁻¹ • (R g v-R 0 v))=g⁻¹ • (cfc f (R g) v-cfc f (R 0) v)
  dsimp only [F]
  rw [zero,split_column _ hg (heat_diff T) a v,eigen]
  exact ((cfc (dslope f a) (R g)).restrictScalars ℝ).map_smul _ _

/-- U is the unperturbed inverse square root of the shifted energy.
B represents the hopping form in its energy norm. -/
def formResolvent (U B : Op H) (g : ℝ) : Op H := U * Ring.inverse (1 + g • B) * U

omit [Nontrivial H] in
private theorem form_derivative (U B : Op H) :
    HasDerivAt (formResolvent U B) (-(U*B*U)) 0 := by
  have ha : HasDerivAt (fun g : ℝ => (1:Op H)+g • B) B 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const B).const_add 1
  have hi₀ := hasFDerivAt_ringInverse (𝕜:=ℝ) (1:(Op H)ˣ)
  have hi₁ : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ (Op H) 1 1) ((1:Op H)+(0:ℝ) • B) := by simpa only [zero_smul,add_zero,inv_one,Units.val_one] using hi₀
  have hi := hi₁.comp_hasDerivAt (0:ℝ) ha
  simpa [formResolvent,Function.comp_def,ContinuousLinearMap.mulLeftRight_apply] using (hi.const_mul U).mul_const U

omit [Nontrivial H] in
private theorem form_sa {U B : Op H} (hU : IsSelfAdjoint U) (hB : IsSelfAdjoint B) (g : ℝ) :
    IsSelfAdjoint (formResolvent U B g) := by
  change star (U*Ring.inverse (1+g • B)*U)=_
  simp only [star_mul,←Ring.inverse_star,star_add,star_smul,star_trivial,star_one,hU.star_eq,hB.star_eq,mul_assoc,formResolvent]

omit [Nontrivial H] in
/-- The resolvent solves the perturbed variational equation on the form
domain parametrized by x ↦ U x. The representing vector is unique. -/
theorem form_resolvent_weak_solution {U : Op H} (hU : IsSelfAdjoint U) (B : Op H) (g : ℝ)
    (hu : IsUnit (1+g • B)) (f : H) :
    ∃! z : H, (∀ y, ⟪y,(1+g • B : Op H) z⟫=⟪U y,f⟫) ∧ U z=formResolvent U B g f := by
  let A : Op H := 1+g • B
  let z := (Ring.inverse A) (U f)
  have idA : A z=U f := by
    change (A*Ring.inverse A) (U f)=_
    rw [Ring.mul_inverse_cancel A hu,ContinuousLinearMap.one_apply]
  have pair (y : H) : ⟪U y,f⟫=⟪y,U f⟫ := by
    have h := U.adjoint_inner_left f y
    simpa only [←ContinuousLinearMap.star_eq_adjoint,hU.star_eq] using h
  refine ⟨z,⟨fun y => (congrArg (fun q => ⟪y,q⟫) idA).trans (pair y).symm,rfl⟩,?_⟩
  intro z' hz
  have eqn : A z'=U f := ext_inner_left ℂ (fun y => (hz.1 y).trans (pair y))
  change z'=(Ring.inverse A) (U f)
  rw [←eqn,←ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel A hu,ContinuousLinearMap.one_apply]

/-- Vacuum-to-pair response for the actual functional calculus of a form
pencil. The denominator in the normalized response can be differentiated
from this same pencil. No differentiation hypothesis on a correlator. -/
theorem form_slab_vacuum_variation {U B : Op H} (hU : IsSelfAdjoint U) (hB : IsSelfAdjoint B)
    (T a : ℝ) (v : H) (eigen : (U*U) v=a • v) :
    HasDerivAt (fun g => cfc (inverseHeat T) (formResolvent U B g) v)
      (cfc (dslope (inverseHeat T) a) (U*U) (-(U*B*U) v)) 0 := by
  have hd := form_derivative U B
  have hz : formResolvent U B 0=U*U := by simp [formResolvent]
  have col := ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [←hz] at eigen ⊢
  exact vacuum_heat_column_derivative _ (Eventually.of_forall (form_sa hU hB)) hd.continuousAt T a v _ eigen (by simpa using col)

end UV.SeamResummed

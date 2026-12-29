import UV.OpticalEndpointFormBasis

/-! Particle projectors and support on finite occupation superpositions. The projector acts diagonally even with arbitrary photon occupations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K]

open ContinuousLinearMap
def active (x:Test K Γ) :Finset K:=x.support.biUnion Prod.fst
theorem active_of (x:Test K Γ) (a:Label K Γ) (h:x a≠0) {i:K} (k:i∈a.1):
    i∈active x:=Finset.mem_biUnion.mpr ⟨a,Finsupp.mem_support_iff.mpr h,k⟩

theorem idle [DecidableEq Γ] (x:Test K Γ) {i:K} (h:i∉active x):
    annihilator i (embed _ x)=0:=by
  apply lp.ext
  funext ⟨s,γ⟩
  rw [annihilator_apply,embed_at]
  by_cases k:i∈s
  · simp [k]
  have z:x (toggle i s,γ)=0:=by
    by_contra b
    exact h (active_of x _ b (by simp [k]))
  simp [z]

theorem occupy (x:Fock K Γ) (i:K) (a:Label K Γ):
    creator i (annihilator i x) a=if i∈a.1 then x a else 0:=by
  obtain ⟨s,γ⟩:=a
  by_cases h:i∈s <;> simp [annihilator_apply,creator_apply,h,←mul_assoc,Occupation.sign,←Complex.ofReal_mul]

theorem unit_car (i:K):‖annihilator (Γ:=Γ) i‖≤1 ∧ ‖creator (Γ:=Γ) i‖≤1:=by
  have h:=occupation_mixed (Γ:=Γ) i i
  rw [if_pos rfl] at h
  simpa only [occupation_adjoint,Real.sqrt_one] using
    car_field_norm (annihilator (Γ:=Γ) i) (s:=1) zero_le_one (by simpa using h)

theorem ann_bound (i:K) (x:Fock K Γ):‖annihilator i x‖≤‖x‖:=
  ((annihilator i).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_car _).1)
theorem cre_bound (i:K) (x:Fock K Γ):‖creator i x‖≤‖x‖:=
  ((creator i).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_car _).2)

theorem ann_swap {i j:K} {x:Fock K Γ} (h:annihilator i x=0):
    annihilator i (annihilator j x)=0:=by
  have a:=DFunLike.congr_fun (occupation_anticommutes i j) x
  simpa only [add_apply,mul_apply,h,map_zero,add_zero,zero_apply] using a

theorem cre_swap {i j:K} {x:Fock K Γ} (h:annihilator i x=0) (k:j≠i):
    annihilator i (creator j x)=0:=by
  have a:=DFunLike.congr_fun (occupation_mixed j i) x
  simpa only [star_eq_adjoint,occupation_adjoint,add_apply,mul_apply,h,map_zero,zero_add,
    if_neg k,zero_apply] using a

end Band

end UV.WilsonForm

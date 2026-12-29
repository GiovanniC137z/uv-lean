import UV.OpticalEndpointFormCap

/-! The second moments of all occupied annihilation rows and the norm are unchanged on integrating over the Maxwell coordinate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ))

theorem atom_equal (a b:Label K Γ):
    ⟪atom a,atom b⟫=(if a.2=b.2 then (1:ℂ) else 0)*⟪atom (a.1,()),atom (b.1,())⟫:=by
  obtain ⟨s,k⟩:=a;obtain ⟨t,l⟩:=b
  by_cases h:k=l <;> simp [basis_delta,h]

theorem atom_occ (a b:Label K Γ) (i:K):
    ⟪atom a,creator i (annihilator i (atom b))⟫=if i∈a.1 then ⟪atom a,atom b⟫ else 0:=by
  rw [basis_pair,occupy,basis_pair]

theorem lift_ann (i:K):lifts (creator (Γ:=Unit) i*annihilator i)
    (creator (Γ:=Γ) i*annihilator i):=by
  intro a b
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,atom_occ,atom_occ,atom_equal a b]
  by_cases h:i∈a.1 <;> simp [h]

theorem lift_id:lifts (1:Matter K→L[ℂ] Matter K) (1:Fock K Γ→L[ℂ] Fock K Γ):=
  fun a b=>atom_equal a b

theorem sample_norm (x:Test K Γ):Integrable (fun t=>‖read P t x‖^2) μ ∧
    (∫ t,‖read P t x‖^2 ∂μ)=‖embed _ x‖^2:=by
  have h:=pair_read P _ _ lift_id x x
  simp only [ContinuousLinearMap.one_apply] at h
  simp_rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact ⟨h.1.re,by rw [integral_re h.1,h.2]⟩

theorem sample_ann (x:Test K Γ) (i:K):
    Integrable (fun t=>‖annihilator i (read P t x)‖^2) μ ∧
    (∫ t,‖annihilator i (read P t x)‖^2 ∂μ)=‖annihilator i (embed _ x)‖^2:=by
  have h:=pair_read P _ _ (lift_ann i) x x
  simp only [ContinuousLinearMap.mul_apply,←occupation_adjoint,
    ContinuousLinearMap.adjoint_inner_right] at h
  simp_rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact ⟨h.1.re,by rw [integral_re h.1,h.2]⟩

end Band

end UV.WilsonForm

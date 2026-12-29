import UV.OpticalEndpointFormCount

/-! Equal-time photon representation on occupation tests. The same photon configuration is used for the bra, ket and link. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ))

abbrev Matter (K:Type):=Fock K Unit

def read (t:Ω):Test K Γ→ₗ[ℂ] Matter K:=
  Finsupp.linearCombination ℂ (fun a:Label K Γ=>P a.2 t • atom (a.1,()))

omit [DecidableEq Γ] in
theorem sample_single (t:Ω) (a:Label K Γ) (z:ℂ):
    read P t (Finsupp.single a z)=z • (P a.2 t • atom (a.1,())):=
  Finsupp.linearCombination_single ..

omit [DecidableEq Γ] in
theorem sample_m (x:Test K Γ):StronglyMeasurable (fun t=>read P t x):=by
  induction x using Finsupp.induction_linear with
  | zero=>simp only [map_zero];exact stronglyMeasurable_const
  | add x y a b=>simp only [map_add];exact a.add b
  | single a z=>
    simp only [sample_single]
    exact ((Lp.stronglyMeasurable (P a.2)).smul_const (atom (a.1,()))).const_smul z

omit [DecidableEq Γ] in
theorem sample_idle (x:Test K Γ) {i:K} (h:i∉active x) (t:Ω):
    annihilator i (read P t x)=0:=by
  change annihilator i (∑ a∈x.support,x a • (P a.2 t • atom (a.1,())))=0
  rw [map_sum]
  refine Finset.sum_eq_zero fun a ha=>?_
  have b:i∉active (Finsupp.single (a.1,()) (1:ℂ)):=by
    have k:i∉a.1:=fun p=>h (Finset.mem_biUnion.mpr ⟨a,ha,p⟩)
    unfold active
    rw [Finsupp.support_single_ne_zero _ one_ne_zero,Finset.singleton_biUnion]
    exact k
  rw [map_smul,map_smul,atom,←embed_one,idle _ b,smul_zero,smul_zero]

theorem basis_delta (i j:I):⟪atom i,atom j⟫=if i=j then 1 else 0:=by
  rw [basis_pair]
  by_cases e:i=j
  · subst j;simp [atom]
  rw [if_neg e,atom,lp.single_apply_ne _ _ _ e]

end Band

end UV.WilsonForm

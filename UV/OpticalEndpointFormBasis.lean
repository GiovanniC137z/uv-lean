import UV.OpticalEndpointFormBound
import UV.NeutralTipPairCreation

/-! The algebraic finite-coordinate core is dense in the joint occupation space, with no bound on the number of particles or photon excitations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]


abbrev FiniteVec (I:Type):=I→₀ℂ
abbrev Hilbert (I:Type):=ℓ²(I,ℂ)
abbrev Label (K Γ:Type):=Finset K × Γ
abbrev Test (K Γ:Type):=FiniteVec (Label K Γ)

def atom (i:I):Hilbert I:=lp.single 2 i 1
def embed (I:Type) [DecidableEq I]:FiniteVec I→ₗ[ℂ] Hilbert I:=Finsupp.linearCombination ℂ atom

theorem embed_one (i:I) (c:ℂ) :embed I (Finsupp.single i c)=lp.single 2 i c:=by
  rw [embed,Finsupp.linearCombination_single,atom,←lp.single_smul,smul_eq_mul,mul_one]
theorem embed_at (x:FiniteVec I) (i:I):embed I x i=x i:=by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add x y a b=>simp [a,b]
  | single j c=>
    rw [embed_one]
    by_cases k:i=j
    · subst j;simp
    exact (lp.single_apply_ne _ _ _ k).trans (Finsupp.single_eq_of_ne k).symm

theorem faithful (I:Type) [DecidableEq I]:Function.Injective (embed I):=by
  intro x y h
  exact Finsupp.ext fun i=>by rw [←embed_at x,←embed_at y,h]
theorem total (I:Type) [DecidableEq I]:DenseRange (embed I):=by
  intro z
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num:(2:ℝ≥0∞)≠⊤) z)
  refine .of_forall fun s=>⟨∑ i∈s,Finsupp.single i (z i),?_⟩
  rw [map_sum];exact Finset.sum_congr rfl fun _ _=>embed_one ..

theorem resolve (x:FiniteVec I):embed I x=∑ i∈x.support,x i • atom i:=rfl
theorem norm_atom (i:I):‖atom i‖=1:=by simp [atom]
theorem basis_pair (i:I) (x:Hilbert I):⟪atom i,x⟫=x i:=by
  rw [atom,lp.inner_single_left,RCLike.inner_apply];simp


end Band

end UV.WilsonForm

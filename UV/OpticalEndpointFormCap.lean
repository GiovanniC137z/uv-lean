import UV.OpticalEndpointFormReader

/-! Testing a fixed matter operator in the photon representation gives its exact spectator lift, in particular for each occupation projector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ))

variable (L:Matter K→L[ℂ] Matter K) (G:Fock K Γ→L[ℂ] Fock K Γ)
def lifts :Prop:=∀ a b:Label K Γ,⟪atom a,G (atom b)⟫=
    (if a.2=b.2 then (1:ℂ) else 0)*⟪atom (a.1,()),L (atom (b.1,()))⟫

theorem embed_single (i:I) (z:ℂ):embed I (Finsupp.single i z)=z • atom i:=
  Finsupp.linearCombination_single ..

theorem pair_single (h:lifts L G) (a b:Label K Γ) (z w:ℂ):
    let F:=fun t=>⟪read P t (Finsupp.single a z),L (read P t (Finsupp.single b w))⟫
    Integrable F μ ∧ (∫ t,F t ∂μ)=⟪embed _ (Finsupp.single a z),G (embed _ (Finsupp.single b w))⟫:=by
  intro F
  let A:=conj z*w*⟪atom (a.1,()),L (atom (b.1,()))⟫
  have eq:F=fun t=>⟪P a.2 t,P b.2 t⟫*A:=by
    funext t
    dsimp only [F,A]
    simp only [sample_single,map_smul,inner_smul_left,inner_smul_right,RCLike.inner_apply]
    ring
  rw [eq]
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (P _) (P _)).mul_const A,?_⟩
  rw [integral_mul_const,←L2.inner_def,orthonormal_iff_ite.mp P.orthonormal,embed_single,
    embed_single,map_smul,inner_smul_left,inner_smul_right,h a b]
  dsimp only [A];ring

theorem pair_read (h:lifts L G) (x y:Test K Γ):
    Integrable (fun t=>⟪read P t x,L (read P t y)⟫) μ ∧
    (∫ t,⟪read P t x,L (read P t y)⟫ ∂μ)=⟪embed _ x,G (embed _ y)⟫:=by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add x y a b=>
    simp only [map_add,inner_add_left]
    exact ⟨a.1.add b.1,by rw [integral_add a.1 b.1,a.2,b.2]⟩
  | single a z=>
    induction y using Finsupp.induction_linear with
    | zero=>simp
    | add x y a b=>
      simp only [map_add,inner_add_right]
      exact ⟨a.1.add b.1,by rw [integral_add a.1 b.1,a.2,b.2]⟩
    | single b w=>exact pair_single P L G h a b z w

end Band

end UV.WilsonForm

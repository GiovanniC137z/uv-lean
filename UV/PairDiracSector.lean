import UV.PairDiracJacobian
import UV.PairDiracOpenSource

/-! The finite physical heat variation and the continuum row agree
at every sufficiently large section. There is no uniform-section
limit under a divergent vacuum trace. Conservation refers to the
original momenta, before the diagonal subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    {L m : ℝ} (d : ℕ) (hL : 0<L) (hm : 0<m) (x : Data ι) (S : Finset ι)

omit [Fintype ι] in
theorem conserved_sites {p : K → Momentum} (hp : Function.Injective p)
    (hs : S≠∅) (hk : (∑ k∈S,transfers x k)=0)
    {i : K} (hc : Contains p (transfers x) i S) (t : ℝ) (ht : 0<t) (L m : ℝ) :
    let U := waves p (pol x) (transfers x)
    slot (evolved d U S L m (grid p) t) i i=unscaled S d L m x t (p i) :=
  heat_row d L m ht x hs hp hc hk

omit [Fintype ι] in
include hL hm in
theorem section_value (l : List ι) (hl : l.Nodup) (hs : l.toFinset≠∅)
    {p : K → Momentum} (hp : Function.Injective p) {i : K}
    (hc : Contains p (transfers x) i l.toFinset)
    (hk : (∑ k∈l.toFinset,transfers x k)=0) :
    let U := waves p (pol x) (transfers x)
    slot (mixed U (closedAction d U L m) l (grid p)) i i=
      ∫ t,unscaled l.toFinset d L m x t (p i) ∂dt := by
  letI : Nonempty K := ⟨i⟩
  dsimp only
  rw [mixed_action d hL hm (grid_hermitian p) _ l hl,←project_eq,
    ←(project i i).integral_comp_comm (evolved_int d hL hm _ _ (grid_hermitian p))]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    (fun t ht => heat_row d L m ht x hs hp hc hk))

theorem continuum_source (ha : 2≤S.card) (P : Spin →L[ℂ] ℂ) (p : Momentum) :
    Integrable (fun t => ∫ k,unscaled S d L (2*m) x t k) dt ∧
    P (∫ t,(∫ k,unscaled S d L (2*m) x t k) ∂dt)=complete d hL hm P S true (x,p) := by
  obtain ⟨A,hA⟩ := closed_vertex d hL (show 0<2*m by positivity) S ha
  have he : (fun t => ∫ k,unscaled S d L (2*m) x t k) =ᵐ[dt] charged d L (2*m) S x :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => (physical_row S d _ _ x ht).2)
  exact ⟨(hA.2 x).1.congr he.symm,congrArg P (integral_congr_ae he)⟩

end UV.PairPlane.Diagonal

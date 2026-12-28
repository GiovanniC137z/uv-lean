import UV.PairDiracIdentification
import UV.PairDiracDominator

/-! The selected Fourier coefficient stabilizes exactly on each
sufficiently large section. For a physical plane of transfer Q,
the row-to-column increment in these formulas is q = −Q.
Original momentum conservation is imposed before rooting. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Classical
open scoped Matrix.Norms.L2Operator
variable {K ι : Type} [Fintype K] [DecidableEq K] [DecidableEq ι]
    (D : Rule) (u q : ι → Momentum) {S : Finset ι} (hS : S≠∅)

def lineTerm (S : Finset ι) (k : Momentum) (s : Bool) (w : ℝ) :=
  mult D (rim w s) • jet (w,s) u q ∅ (profile D) S k

def rowValue (S : Finset ι) (k : Momentum) :=
  denomC⁻¹ • ((∫ w,lineTerm D u q S k false w)-(∫ w,lineTerm D u q S k true w))

include hS
theorem project_term {p : K → Momentum} (hp : Function.Injective p) {i j : K}
    (hc : Contains p q i S) (he : p j=p i+∑ a∈S,q a) (s : Bool) (w : ℝ) :
    project i j (part D s (grid p) (waves p u q) S w)=lineTerm D u q S (p i) s w := by
  rw [part,if_neg hS,sub_zero,map_smul,project_eq,identify (w,s) u q hp _ S i j hc,
    if_pos he,lineTerm]

theorem transport {p : K → Momentum} (hp : Function.Injective p) {i j : K}
    (hc : Contains p q i S) (he : p j=p i+∑ a∈S,q a) :
    slot (coefficient D (grid p) (waves p u q) S) i j=rowValue D u q S (p i) := by
  letI : Nonempty K := ⟨i⟩
  have h (s) := part_int D (grid_hermitian p) (waves p u q) S s
  rw [←project_eq,coefficient,if_neg hS,zero_add,map_smul,map_sub,
    ← (project i j).integral_comp_comm (h false),← (project i j).integral_comp_comm (h true)]
  simp_rw [project_term D u q hS hp hc he]
  rfl

theorem diagonal_term {p : K → Momentum} (hp : Function.Injective p) (i : K)
    (hc : Contains p q i S) (he : ∑ a∈S,q a=0) :
    slot (coefficient D (grid p) (waves p u q) S) i i=rowValue D u q S (p i) :=
  transport D u q hS hp hc (by rw [he,add_zero])

theorem term_int (k : Momentum) (s : Bool) : Integrable (lineTerm D u q S k s) := by
  obtain ⟨P,i,hi,hc⟩ := sector_exists k q S
  obtain ⟨j,hj⟩ := hc S (Finset.Subset.refl S)
  letI : Nonempty P := ⟨i⟩
  have h := part_int D (grid_hermitian (fun i : P => i.val)) (waves (fun i : P => i.val) u q) S s
  refine ((project i j).integrable_comp h).congr (ae_of_all _ fun w => ?_)
  rw [←hi]
  exact project_term D u q hS Subtype.val_injective hc hj s w

end UV.PairPlane.Diagonal

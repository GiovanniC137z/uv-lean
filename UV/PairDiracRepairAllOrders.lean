import UV.PairDiracRepairNormalize
import UV.PairDiracRepairSplit
import UV.PairDiracRepairChords
import UV.PairDiracRepairSlabTests
import UV.PairDiracRepairElectric
import UV.PairDiracRepairOrientation

/-! Fixed-width bare coefficients. The data of a contraction record incidence, vertices, tests and finite auxiliary coordinates. The proof supplies finiteness for every input term, the connected vacuum coefficients and the divided tested coefficients. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

structure Contraction (p : Parameters) where
  n : ℕ
  lines : Fin n → Line
  aux : Type
  [ma : MeasurableSpace aux]
  fractions : Measure aux
  [fa : IsFiniteMeasure fractions]
  carrier : Type
  [mc : MeasurableSpace carrier]
  law : Measure carrier
  [fc : SFinite law]
  amplitude : Sample n aux → carrier → ℂ
  ends : List (Leg (Sample n aux))
  form : Diagram p law amplitude ends
  pairing : Matched p.model lines ends

attribute [instance] Contraction.ma Contraction.mc Contraction.fa Contraction.fc

namespace Contraction
variable {p : Parameters}

def term (u : Contraction p) :=
  Term.graph p u.lines u.fractions u.law u.amplitude

theorem absolute (u : Contraction p) : u.term.good :=
  Term.graph_good p u.lines u.fractions u.law u.amplitude u.form u.pairing

def order (u : ℕ → List (Contraction p)) (n : ℕ) : Coeff := (u n).map term

theorem order_good (u : ℕ → List (Contraction p)) (n : ℕ) : Coeff.Good (order u n) := by
  intro t ht
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
  exact v.absolute

end Contraction

open Contraction

theorem fixed_width (p : Parameters) (vac tested : ℕ → List (Contraction p)) (n : ℕ) :
    let c := (zeroChargeVacuum p.model p.T:ℂ)
    let D := order vac
    let A := order tested
    let Q := Coeff.quotient c A D
    let W := Coeff.quotient c (Coeff.derivative D) D
    c ≠ 0 ∧ Coeff.Good (D n) ∧ Coeff.Good (A n) ∧ Coeff.Good (Q n) ∧
      Coeff.Good (W n) ∧ ‖Coeff.sum (Q n)‖ ≤ Coeff.weight (Q n) ∧
      c*Coeff.sum (Q n) + (∑ i : Fin n,Coeff.sum (D (n-i.val))*Coeff.sum (Q i.val)) =
        Coeff.sum (A n) := by
  intro c D A Q W
  obtain ⟨hc,hq,hw,he⟩ := Coeff.normalize_source p (order_good vac) (order_good tested) n
  exact ⟨hc,order_good vac _,order_good tested _,hq,hw,Coeff.abs_sum _,he⟩

theorem unit_hopping (M : Model) (hg : M.g=1) (k : Site) :
    let u := atSite M k
    generator u * generator u =
      (((energy M.m (orderedTorusMomentum M.δ k))^2:ℝ):ℂ) • (1:Spin) := by
  intro u
  unfold generator u atSite
  simp only [hg]
  exact repair_hamiltonian_shell M.ht.le _

end UV.FixedShell

import UV.CTPacketCoordinates

/-! Integration over every free external transfer, including through
exceptional sets. No hard-transfer threshold or packet estimate is
needed here. Every virtual star edge is on both trees and has unit
weight. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)

variable [Fintype E] [DecidableEq E]
  (R : WilsonIncidenceBasis G.Row) (D : WilsonIncidenceBasis G.augmented.Row)
  {L : E → Bool → Bool → OSFourSpace → ℝ}

def enlargedLine (L : E → Bool → Bool → OSFourSpace → ℝ) : G.Aug → OSFourSpace → ℝ :=
  Sum.elim (fun i => L i (G.openEnd (G.src i)) (G.openEnd (G.dst i))) (fun _ _ => 1)

theorem star_integrable (hL : CTPacketInput L) :
    Integrable (fun z : Chart D => ∏ i, G.enlargedLine L i (D.flow 0 z i)) := by
  obtain ⟨W,K,_,hi,hw,hk,hb⟩ := hL.budget 1 zero_lt_one
  let M := max 1 K
  have hm : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have H : G.augmented.Budget G.starEdges (G.enlargedLine L) 1 W M := by
    intro e he q i j a b
    cases e with
    | inr x => exact (he ⟨x,rfl⟩).elim
    | inl e =>
      have h₁ := hb e (G.openEnd (G.src e)) (G.openEnd (G.dst e)) q i j a b
      apply h₁.trans
      have hn (u : Bool) : 0 ≤ (if u then K else W q) := by split <;> first | exact hk | exact hw q
      have hl (u : Bool) : (if u then K else W q) ≤ (if u then M else W q) := by
        split
        · exact le_max_right _ _
        · exact le_rfl
      exact mul_le_mul (hl i) (hl j) (hn j) ((hn i).trans (hl i))
  have aux : ∀ i ∈ G.starEdges, ∀ x, |G.enlargedLine L i x| ≤ M := by
    rintro _ ⟨i,rfl⟩ _
    simp [M,enlargedLine]
  have hmeas (i : G.Aug) : Measurable (G.enlargedLine L i) := by
    cases i with
    | inl e => exact hL.measurable _ _ _
    | inr => exact measurable_const
  exact (paired_integral D 0 (fun _ => G.star_good _ _) G.star_independent
    H hw hm aux hmeas hi).2.1

def freeWeight (L : E → Bool → Bool → OSFourSpace → ℝ) (x : G.Free R) :=
  G.weight R L (G.injection x.1) x.2

theorem free (hL : CTPacketInput L) :
    Measurable (G.freeWeight R L) ∧ Integrable (G.freeWeight R L) := by
  let f := fun i (x : G.Free R) =>
    L i (G.openEnd (G.src i)) (G.openEnd (G.dst i)) (R.flow (G.injection x.1) x.2 i)
  have hm : Measurable (fun x => ∏ i, f i x) :=
    Finset.measurable_prod _ (fun i _ => (hL.measurable i _ _).comp (G.measurable_lift R i))
  refine ⟨Complex.continuous_ofReal.measurable.comp hm,?_⟩
  obtain ⟨T⟩ := G.aug_routing R
  have h : Integrable (fun x => ∏ i, f i x) := by
    apply (G.pull_aug R T (G.star_integrable T hL)).congr
    filter_upwards with x
    simp only [G.lift_balance,Fintype.prod_sum_type,liftFlow,enlargedLine,Sum.elim_inl,Sum.elim_inr,
      Finset.prod_const_one,mul_one,f]
  exact h.ofReal

end CTPacketGraph
end UV.SectorPlane

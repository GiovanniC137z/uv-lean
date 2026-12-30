import UV.PairPlaneMixedLabels

/-! An actual square-free marked word labels the potential and spin slots bijectively. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def index (v : Word j n) (z : Split j) : Fin (marks v z) ≃ Pot v z :=
  (Fintype.equivFin _).symm

def proj (v : Word j n) (z : Split j) (i : Fin (marks v z)) :=
  pLabel v z (index v z i)

variable {v : Word j n}

theorem labels_bijective (hv : multilinear v) (z : Split j) :
    Function.Bijective (Sum.elim (proj v z) (sLabel v z)) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro i
    have h : i ∈ (List.ofFn v).flatMap legs :=
      hv.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨b,hb,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb
    rw [legs_split (v k) (z k), List.mem_append] at hi
    rcases hi with h|h <;> obtain ⟨l,hl⟩ := List.mem_iff_get.mp h
    · refine ⟨.inl ((index v z).symm ⟨k,l⟩),?_⟩
      change pLabel v z (index v z ((index v z).symm ⟨k,l⟩)) = i
      rw [Equiv.apply_symm_apply]
      exact hl
    · exact ⟨.inr ⟨k,l⟩,hl⟩
  · simp only [Fintype.card_sum,Fintype.card_fin,marks,Pot,Curl,Fintype.card_sigma,
      ← Finset.sum_add_distrib]
    apply Eq.trans _ (total_count hv)
    have hp : (∑ i, (1 + contact (v i))) = j + pairs v := by
      simp [Finset.sum_add_distrib,pairs]
    refine Eq.trans ?_ hp
    apply Finset.sum_congr rfl
    intro k _
    rcases v k with i|⟨i,l⟩ <;> cases z k <;> rfl

def ordering (hv : multilinear v) (z : Split j) :
    (Fin (marks v z) ⊕ Curl v z) ≃ Fin n :=
  Equiv.ofBijective _ (labels_bijective hv z)

theorem product_split (hv : multilinear v) (z : Split j) {M : Type*} [CommMonoid M]
    (f : Fin n → M) :
    (∏ i, f (proj v z i)) * (∏ i, f (sLabel v z i)) = ∏ i, f i := by
  have h := Equiv.prod_comp (ordering hv z) f
  rw [Fintype.prod_sum_type] at h
  exact h

theorem proj_injective (hv : multilinear v) (z : Split j) :
    Function.Injective (proj v z) :=
  (ordering hv z).injective.comp Sum.inl_injective

end UV.PairPlane.Rooted

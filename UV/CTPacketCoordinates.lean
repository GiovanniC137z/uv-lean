import UV.CTPacketAugment

/-! Recover the independent external injections and physical chord
momenta from the enlarged incidence system. This is an actual linear
equivalence. Integrability needs only equivalence of Haar measures,
so no choice of normalization for an arbitrary cycle basis is needed. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)

variable [Fintype E] [DecidableEq E]
  (R : WilsonIncidenceBasis G.Row) (D : WilsonIncidenceBasis G.augmented.Row)

abbrev Free := G.Transfers × Chart R

def liftFlow (x : G.Free R) : G.Aug → OSFourSpace :=
  Sum.elim (R.flow (G.injection x.1) x.2) x.1

def toAug (x : G.Free R) : Chart D := fun j => G.liftFlow R x j.val

def fromAug (z : Chart D) : G.Free R :=
  (fun i => D.flow 0 z (Sum.inr i),fun j => D.flow 0 z (Sum.inl j.val))

theorem lift_balance (x : G.Free R) : D.flow 0 (G.toAug R D x) = G.liftFlow R x := by
  symm
  apply D.unique_flow _ _ _ (fun _ => rfl)
  intro l
  rw [Fintype.sum_sum_type]
  change (∑ i : E, (R.flow (G.injection x.1) x.2 i l) • G.Row i) +
    (∑ i : ↥G.marked, (x.1 i l) • G.augmented.Row (Sum.inr i)) = 0
  rw [R.balance,G.star_sum,add_neg_cancel]

theorem split_balance (z : Chart D) : G.liftFlow R (G.fromAug R D z) = D.flow 0 z := by
  let x := G.fromAug R D z
  have h : (fun i : E => D.flow 0 z (Sum.inl i)) = R.flow (G.injection x.1) x.2 := by
    apply R.unique_flow _ _ _ (fun _ => rfl)
    intro l
    have he := D.balance 0 z l
    rw [Fintype.sum_sum_type] at he
    change (∑ i : E, (D.flow 0 z (Sum.inl i) l) • G.Row i) +
      (∑ i : ↥G.marked, (x.1 i l) • G.augmented.Row (Sum.inr i)) = 0 at he
    rw [G.star_sum,←sub_eq_add_neg,sub_eq_zero] at he
    exact he
  funext i
  cases i with
  | inl i => exact (congrFun h i).symm
  | inr => rfl

omit [Fintype E] [DecidableEq E] in
private theorem zero_offset (i : D.tree) : D.offset 0 i = 0 := by
  ext j
  change D.basis.repr (0 : Fin n → ℝ) i = 0
  simp

def chart : Chart D ≃ₗ[ℝ] G.Free R where
  toFun := G.fromAug R D
  invFun := G.toAug R D
  left_inv z := by
    funext j
    rw [toAug,G.split_balance,D.chord_flow]
  right_inv x := by
    simp only [fromAug,G.lift_balance,liftFlow,Sum.elim_inr,Sum.elim_inl,R.chord_flow]
  map_add' x y := by
    have he (i : G.Aug) : D.flow 0 (x+y) i = D.flow 0 x i + D.flow 0 y i := by
      simp only [WilsonIncidenceBasis.flow]
      split <;> simp [WilsonIncidenceBasis.onTree,wilsonAffineTransfer,G.zero_offset]
    apply Prod.ext <;> funext j <;> exact he _
  map_smul' t x := by
    have he (i : G.Aug) : D.flow 0 (t • x) i = t • D.flow 0 x i := by
      simp only [WilsonIncidenceBasis.flow]
      split <;> simp [WilsonIncidenceBasis.onTree,wilsonAffineTransfer,G.zero_offset]
    apply Prod.ext <;> funext j <;> exact he _

theorem pull_aug {f : Chart D → ℝ} (hf : Integrable f) :
    Integrable (fun x => f (G.toAug R D x)) := by
  let U := (G.chart R D).symm.toContinuousLinearEquiv
  haveI : (volume : Measure (G.Free R)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure G.Transfers) (volume : Measure (Chart R))
  haveI : Measure.IsAddHaarMeasure (volume.map U) := U.isAddHaarMeasure_map volume
  have hj : Integrable f (volume.map U) := by
    rw [Measure.isAddLeftInvariant_eq_smul (volume.map U) (volume : Measure (Chart D))]
    exact hf.smul_measure ENNReal.coe_ne_top
  exact (integrable_map_measure hj.aestronglyMeasurable U.continuous.aemeasurable).mp hj

theorem measurable_lift (i : E) :
    Measurable (fun x : G.Free R => R.flow (G.injection x.1) x.2 i) := by
  obtain ⟨T⟩ := G.aug_routing R
  have he (x : G.Free R) : R.flow (G.injection x.1) x.2 i =
      T.flow 0 (G.toAug R T x) (Sum.inl i) := by rw [G.lift_balance]; rfl
  simp_rw [he]
  exact (T.measurable_flow 0 _).comp (G.chart R T).symm.continuous_of_finiteDimensional.measurable

end CTPacketGraph
end UV.SectorPlane

import UV.CommonSinkBases
import UV.HeatLinkSoftNovOpen

/-! The two chord lists are full Euclidean coordinate systems for the
same affine momentum constraints. Only equivalence of their Haar
measures up to a finite constant is needed for absolute convergence. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure UV.HeatLinkMarks Real
open scoped ENNReal
namespace UV.CommonSink
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}
  {A : E → Fin n → ℝ} (B D : WilsonIncidenceBasis A)

abbrev Chart := B.Chord → OSFourSpace

def changeChart (b : Fin n → OSFourSpace) (z : Chart B) : Chart D :=
  fun i => B.flow b z i

theorem same_flow (b : Fin n → OSFourSpace) (z : Chart B) :
    D.flow b (changeChart B D b z) = B.flow b z :=
  (D.unique_flow _ _ _ (fun _ => rfl) (B.balance b z)).symm

omit [Fintype E] [DecidableEq E] in
private theorem zero_offset (j : B.tree) : B.offset 0 j = 0 := by
  ext k
  change B.basis.repr (0 : Fin n → ℝ) j = 0
  simp

def changeLinear : Chart B ≃ₗ[ℝ] Chart D where
  toFun := changeChart B D 0
  invFun := changeChart D B 0
  left_inv z := by funext c; change D.flow 0 (changeChart B D 0 z) c = _; rw [same_flow,B.chord_flow]
  right_inv z := by funext c; change B.flow 0 (changeChart D B 0 z) c = _; rw [same_flow,D.chord_flow]
  map_add' x y := by
    funext c
    simp only [Pi.add_apply,changeChart,WilsonIncidenceBasis.flow]
    split <;> simp [WilsonIncidenceBasis.onTree,wilsonAffineTransfer,zero_offset]
  map_smul' t x := by
    funext c
    simp only [RingHom.id_apply,Pi.smul_apply,changeChart,WilsonIncidenceBasis.flow]
    split <;> simp [WilsonIncidenceBasis.onTree,wilsonAffineTransfer,zero_offset]

theorem change_integrable (b : Fin n → OSFourSpace) {f : Chart D → ℝ}
    (hf : Integrable f) : Integrable (fun z => f (changeChart B D b z)) := by
  let U := (changeLinear B D).toContinuousLinearEquiv
  have h (z : Chart B) : changeChart B D b z = U z + changeChart B D b 0 := by
    change _ = changeChart B D 0 z + _
    funext c
    simp only [Pi.add_apply,changeChart,WilsonIncidenceBasis.flow]
    split <;> simp [WilsonIncidenceBasis.onTree,wilsonAffineTransfer,zero_offset,add_comm]
  rw [show (fun z => f (changeChart B D b z)) = (fun z => f (U z + changeChart B D b 0)) from funext fun z => congrArg f (h z)]
  have hi := hf.comp_add_right (changeChart B D b 0)
  haveI : IsAddHaarMeasure (volume.map U) := U.isAddHaarMeasure_map volume
  have he := isAddLeftInvariant_eq_smul (volume.map U) (volume : Measure (Chart D))
  have hj : Integrable (fun x => f (x + changeChart B D b 0)) (volume.map U) := by
    rw [he]
    exact hi.smul_measure ENNReal.coe_ne_top
  exact (integrable_map_measure hj.aestronglyMeasurable U.continuous.aemeasurable).mp hj

def budget (a : ℝ) (q : OSFourSpace) := exp (-(2*a*‖q‖)) + photon a q

def cap (a : ℝ) (i : E) (q : OSFourSpace) :=
  if i ∈ B.tree then (1 : ℝ) else budget a q

omit [Fintype E] in
theorem cap_nonneg (a : ℝ) (i : E) (q : OSFourSpace) : 0 ≤ cap B a i q := by
  unfold cap budget photon
  split <;> positivity

theorem cap_integrable (b : Fin n → OSFourSpace) {a : ℝ} (ha : 0<a) :
    Integrable (fun z : Chart B => ∏ i, cap D a i (B.flow b z i)) := by
  have hb : Integrable (budget a) := (continuum_soft_edge_budgets ha).2.2.2.add
    (continuum_soft_edge_budgets ha).1
  have h : Integrable (fun z : Chart D => ∏ i, budget a (z i)) :=
    Integrable.fintype_prod (fun _ : D.Chord => hb)
  apply (change_integrable B D b h).congr
  filter_upwards with z
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => e ∈ D.tree)]
  simp [cap,changeChart]
  exact Finset.prod_congr rfl fun i _ => (if_neg i.property).symm
end UV.CommonSink

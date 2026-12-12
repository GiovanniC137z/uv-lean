import UV.CTPacketHard

/-! Uniform L¹ estimates under changes of grounded routing. At each
external momentum the affine change differs from the one at zero
only by translation. Sum over the finite set of possible trees. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} {A : E → Fin n → ℝ}

variable [Fintype E] [DecidableEq E]

def allCharts (A : E → Fin n → ℝ) : Fintype (WilsonIncidenceBasis A) := by
  apply Fintype.ofInjective WilsonIncidenceBasis.tree
  rintro ⟨B,f,hf⟩ ⟨D,g,hg⟩ h
  change B = D at h
  subst D
  have he : f = g := DFunLike.coe_injective (funext fun j => (hf j).trans (hg j).symm)
  subst g
  rfl

variable (R B : WilsonIncidenceBasis A)

omit [Fintype E] [DecidableEq E] in
private theorem chart_zero_offset (j : R.tree) : R.offset 0 j = 0 := by
  ext k
  change R.basis.repr (0 : Fin n → ℝ) j = 0
  simp

theorem translate (b : Fin n → OSFourSpace) (z : Chart R) :
    changeChart R B b z = changeChart R B 0 (z+(changeLinear R B).symm (changeChart R B b 0)) := by
  have h (w : Chart R) : changeChart R B b w = (changeLinear R B) w + changeChart R B b 0 := by
    change _ = changeChart R B 0 w + _
    funext c
    simp only [Pi.add_apply,changeChart,WilsonIncidenceBasis.flow]
    split <;> simp [WilsonIncidenceBasis.onTree,wilsonAffineTransfer,chart_zero_offset,add_comm]
  rw [h]
  exact (show (changeLinear R B) (z+(changeLinear R B).symm (changeChart R B b 0)) = _
    by rw [map_add,LinearEquiv.apply_symm_apply]).symm

def chartCap (B : WilsonIncidenceBasis A) (W : OSFourSpace → ℝ) (K : ℝ)
    (q : E → OSFourSpace) (i : E) :=
  if i ∈ B.tree then K else W (q i)

def chartCost (B : WilsonIncidenceBasis A) (W : OSFourSpace → ℝ) (K : ℝ)
    (q : E → OSFourSpace) := ∏ i, chartCap B W K q i

variable {W : OSFourSpace → ℝ} {K : ℝ}

theorem chart_rewrite (W : OSFourSpace → ℝ) (K : ℝ) (b : Fin n → OSFourSpace) (z : Chart R) :
    chartCost B W K (R.flow b z) = K^B.tree.card * ∏ i, W (changeChart R B b z i) := by
  rw [chartCost,←Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ B.tree)]
  simp [chartCap,changeChart]
  exact Or.inl (Finset.prod_congr rfl fun i _ => if_neg i.property)

theorem chart_integrable (hw : Integrable W) (K : ℝ) (b : Fin n → OSFourSpace) :
    Integrable (fun z : Chart R => chartCost B W K (R.flow b z)) := by
  simp only [chart_rewrite]
  have h : Integrable (fun z : Chart B => ∏ i, W (z i)) :=
    Integrable.fintype_prod (fun _ : B.Chord => hw)
  exact (change_integrable R B b h).const_mul _

theorem chart_invariant (W : OSFourSpace → ℝ) (K : ℝ) (b : Fin n → OSFourSpace) :
    (∫ z : Chart R, chartCost B W K (R.flow b z)) =
      ∫ z : Chart R, chartCost B W K (R.flow 0 z) := by
  let F := fun z : Chart R => K^B.tree.card * ∏ i, W (changeChart R B 0 z i)
  have h (z : Chart R) : chartCost B W K (R.flow b z) =
      F (z+(changeLinear R B).symm (changeChart R B b 0)) := by
    rw [chart_rewrite,translate]
  simp only [h,integral_add_right_eq_self,chart_rewrite]
  rfl

def chartSum (A : E → Fin n → ℝ) (W : OSFourSpace → ℝ) (K : ℝ) (q : E → OSFourSpace) :=
  letI := allCharts A
  ∑ B : WilsonIncidenceBasis A, chartCost B W K q

theorem chart_sum_le (hw : ∀ q, 0 ≤ W q) (hk : 0 ≤ K) (q : E → OSFourSpace) :
    chartCost B W K q ≤ chartSum A W K q := by
  letI := allCharts A
  apply Finset.single_le_sum (f := fun D => chartCost D W K q) _ (Finset.mem_univ B)
  exact fun D _ => Finset.prod_nonneg fun i _ => by unfold chartCap; split <;> first | exact hk | exact hw _

theorem chart_sum_integrable (hw : Integrable W) (K : ℝ) (b : Fin n → OSFourSpace) :
    Integrable (fun z : Chart R => chartSum A W K (R.flow b z)) := by
  letI := allCharts A
  exact integrable_finset_sum _ (f := fun B z => chartCost B W K (R.flow b z))
    (fun B _ => chart_integrable R B hw K b)

theorem chart_sum_invariant (hw : Integrable W) (K : ℝ) (b : Fin n → OSFourSpace) :
    (∫ z : Chart R, chartSum A W K (R.flow b z)) =
      ∫ z : Chart R, chartSum A W K (R.flow 0 z) := by
  letI := allCharts A
  unfold chartSum
  rw [integral_finset_sum _ (fun B _ => chart_integrable R B hw K b),
    integral_finset_sum _ (fun B _ => chart_integrable R B hw K 0)]
  exact Finset.sum_congr rfl fun B _ => chart_invariant R B W K b

end CTPacketGraph
end UV.SectorPlane

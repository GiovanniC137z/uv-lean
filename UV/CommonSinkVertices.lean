import UV.CommonSinkEdges
import UV.HeatLinkLogSewing

/-! All external data enter the grounded equations with a plus sign.
The two appearances of a self-contraction are distinct marked slots.
The root retains readouts but imposes no conservation equation. -/
noncomputable section
open MeasureTheory Real UV.HeatLinkMarks UV.SectorPlane
namespace UV.CommonSink
variable {E X : Type} [Fintype E] [Fintype X] {n : ℕ}

structure Data (E X : Type) [Fintype E] [Fintype X] (n : ℕ) where
  s : E → Option (Fin n)
  d : E → Option (Fin n)
  ext : X → Option (Fin n)
  p : X → OSFourSpace
  left : E → UnitVector OSFourSpace
  right : E → UnitVector OSFourSpace
  outer : X → UnitVector OSFourSpace
  r : Fin n → ℕ
  first : ∀ v, Fin (r v)
  chart : ∀ v, Fin (r v) ≃ HeatSlots s d ext (some v)

namespace Data
variable (G : Data E X n)

def offset (v : Fin n) := ∑ x with G.ext x = some v, G.p x

def transfer (q : E → OSFourSpace) (v : Fin n) :
    HeatSlots G.s G.d G.ext (some v) → OSFourSpace :=
  Sum.elim (Sum.elim (fun i => q i.val) (fun i => -q i.val)) (fun i => G.p i.val)

def pol (v : Fin n) : Fin (G.r v) → UnitVector OSFourSpace :=
  (Sum.elim (Sum.elim (fun i : HeatFiber G.s (some v) => G.left i.val)
    (fun i : HeatFiber G.d (some v) => G.right i.val))
    (fun i : HeatFiber G.ext (some v) => G.outer i.val)) ∘ G.chart v

def momenta (q : E → OSFourSpace) (v : Fin n) := G.transfer q v ∘ G.chart v

def product (a : ℝ) (q : E → OSFourSpace) (v : Option (Fin n)) :=
  (∏ i with G.s i = v, leg a (G.s i) (q i)) * (∏ i with G.d i = v, leg a (G.d i) (q i)) *
    ∏ x with G.ext x = v, leg a (G.ext x) (G.p x)

theorem product_closed (a : ℝ) (q : E → OSFourSpace) (v : Fin n) :
    (∏ i, softLeg a (G.momenta q v i)) = G.product a q (some v) := by
  have hn (w : OSFourSpace) : softLeg a (-w) = softLeg a w := by simp [softLeg]
  have hh := (G.chart v).prod_comp (fun j => softLeg a (G.transfer q v j))
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at hh
  refine hh.trans ?_
  simp only [transfer,Sum.elim_inl,Sum.elim_inr,hn,product]
  rw [Finset.prod_coe_sort _ (fun i => softLeg a (q i)),
    Finset.prod_coe_sort _ (fun i => softLeg a (q i)),
    Finset.prod_coe_sort _ (fun i => softLeg a (G.p i))]
  congr 1
  · congr 1 <;> apply Finset.prod_congr rfl <;> intro i hi <;> simp [leg,(Finset.mem_filter.mp hi).2]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [leg,(Finset.mem_filter.mp hi).2]

variable [DecidableEq E] (R : WilsonIncidenceBasis (Row G.s G.d))

theorem conserve (z : Chart R) (v : Fin n) :
    (∑ i, G.momenta (R.flow G.offset z) v i) = 0 := by
  let q := R.flow G.offset z
  have hh := (G.chart v).sum_comp (G.transfer q v)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hh
  refine hh.trans ?_
  simp only [transfer,Sum.elim_inl,Sum.elim_inr,Finset.sum_neg_distrib]
  rw [Finset.sum_coe_sort _ (fun i => q i),Finset.sum_coe_sort _ (fun i => q i),
    Finset.sum_coe_sort _ (fun i => G.p i)]
  change _ + _ + G.offset v = 0
  ext k
  have h := congrFun (R.balance G.offset z k) v
  have coord (T : Finset E) : (∑ i ∈ T, q i) k = ∑ i ∈ T, q i k :=
    map_sum (EuclideanSpace.proj k : OSFourSpace →L[ℝ] ℝ) q T
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Row,groundedNetworkIncidence,
    Matrix.row_apply,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib] at h
  simp only [PiLp.add_apply,PiLp.neg_apply,PiLp.zero_apply,coord]
  simp only [Finset.sum_filter]
  dsimp [q] at *
  linarith

theorem measurable_momenta (v : Fin n) :
    Measurable (fun z : Chart R => G.momenta (R.flow G.offset z) v) := by
  apply measurable_pi_lambda
  intro i
  simp only [momenta,Function.comp_apply]
  rcases G.chart v i with (j|j)|j
  · exact R.measurable_flow _ j.val
  · exact (R.measurable_flow _ j.val).neg
  · exact measurable_const

def vertex (a m e : ℝ) (q : E → OSFourSpace) : Option (Fin n) → ℂ
  | none => (G.product a q none : ℂ)
  | some v => polarizedLogVertex a m e (G.first v) (G.pol v) (G.momenta q v)

def weight (a m e : ℝ) (z : Chart R) : ℂ :=
  (∏ i, (barePhoton (G.left i) (G.right i) (R.flow G.offset z i) : ℂ)) *
    ∏ v, G.vertex a m e (R.flow G.offset z) v

set_option maxHeartbeats 350000 in
theorem measurable_weight {a m : ℝ} (ha : 0<a) (hm : 0<m) (e : ℝ) :
    Measurable (G.weight R a m e) := by
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    apply Complex.measurable_ofReal.comp
    exact (((wilson_transverse_entry_measurable (G.left i) (G.right i)).div
      (measurable_norm.pow_const (2:ℕ))).comp (R.measurable_flow G.offset i))
  apply Finset.measurable_prod
  rintro (_|v) _
  · have hl (v : Option (Fin n)) : Measurable (leg a v) := by
      unfold leg softLeg
      by_cases h : v = none <;> simp only [h,↓reduceIte] <;> fun_prop
    simp only [vertex,product]
    apply Complex.measurable_ofReal.comp
    apply Measurable.mul _ measurable_const
    apply Measurable.mul
    · exact Finset.measurable_prod _ fun i _ => (hl (G.s i)).comp (R.measurable_flow G.offset i)
    · exact Finset.measurable_prod _ fun i _ => (hl (G.d i)).comp (R.measurable_flow G.offset i)
  · have eq : (fun z : Chart R => G.vertex a m e (R.flow G.offset z) (some v)) =
        (fun z => heatLogVertex a m e (G.pol v) (G.momenta (R.flow G.offset z) v)) := by
      funext z
      exact polarizedLogVertex_eq ha hm e (G.first v) (G.pol v) _ (G.conserve R z v)
    rw [eq]
    have hc : Measurable (fun _ : Chart R => G.pol v) := measurable_const
    have H := (heatLogVertex_measurable (r:=G.r v) ha hm e).comp
      (hc.prodMk (G.measurable_momenta R v))
    exact H
end Data
end UV.CommonSink

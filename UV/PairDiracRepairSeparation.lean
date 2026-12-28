import UV.PairDiracRepairWilson
import UV.PairDiracRepairDifference

/-! Uniform momentum comparison for the two halves of the kinetic square at their common intermediate point. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {X : Type} [MeasurableSpace X] {n m : ℕ}

theorem point_meas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : K → E} (hf : ContDiff ℝ ∞ f)
    (l : Chord X n) {k : X → K} (hk : Measurable k) :
    Measurable (fun x => mark f (axis l x) (k x)) := by
  have h : Measurable (fun z : K × (Fin n → Site) =>
      mark f (fun i => (l i).direction (z.2 i)) z.1) :=
    measurable_from_prod_countable_left (fun b =>
      (mark_cont hf (fun i => (l i).direction (b i))).measurable)
  exact h.comp (hk.prodMk (measurable_pi_lambda _ fun i => (l i).measurable))

theorem large_prod (w : Fin n → ℝ) (hw : ∀ i,0≤w i) (s : Finset (Fin n)) :
    1+∑ i ∈ s,w i ≤ ∏ i ∈ s,(1+w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have h := Finset.sum_nonneg (s:=s) (fun j _ => hw j)
    nlinarith [hw i,mul_le_mul_of_nonneg_left ih (hw i)]

theorem distances (l : Chord X n) (x : X) :
    1+‖shift l x‖ ≤ size l x ∧ 1+‖shift l x - transfer l x‖ ≤ size l x := by
  have hp := large_prod (fun i => ‖kick (l i) x‖) (fun i => norm_nonneg _) Finset.univ
  have ht (i : Fin n) := (l i).inside x
  constructor
  · apply le_trans _ hp
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    rw [norm_smul,Real.norm_of_nonneg (ht i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht i).2
  unfold shift transfer
  rw [←Finset.sum_sub_distrib]
  apply le_trans _ hp
  refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [show (l i).fraction x • kick (l i) x - kick (l i) x =
      ((l i).fraction x - 1) • kick (l i) x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
    ⟨by linarith [(ht i).1],by linarith [(ht i).2]⟩)

theorem link_distance (l : Chord X n) (d : Chord X m) (x : X) (b : K) :
    2+‖(b + shift l x)-(b + transfer l x + shift d x)‖ ≤ 2*size l x*size d x := by
  rw [show (b + shift l x)-(b + transfer l x + shift d x) =
    (shift l x - transfer l x)-shift d x by abel]
  have hx := size_one l x
  have hy := size_one d x
  nlinarith [norm_sub_le (shift l x-transfer l x) (shift d x),
    (distances l x).2,(distances d x).1,mul_le_mul_of_nonneg_left hy
      (zero_le_one.trans hx),mul_le_mul_of_nonneg_right hx (zero_le_one.trans hy)]

end UV.FixedShell

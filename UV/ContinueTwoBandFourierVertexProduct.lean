import UV.ContinueTwoBandFourierCycles
import Mathlib.MeasureTheory.Integral.Pi

/-! A closed cycle is one integral over its actual finite list of vertices.
The last spatial and carrier vertex is joined back to the first. -/

noncomputable section
open MeasureTheory

namespace UV.SectorPlane.SlabKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def kernelWord : (n : ℕ) → (Fin (n+1) → Bounded X) → Bounded X
  | 0, K => K 0
  | n+1, K => sew μ (K 0) (kernelWord n (fun j => K j.succ))

def openProduct {n : ℕ} (K : Fin (n+1) → Bounded X) (x y : X) (z : Fin n → X) : ℂ :=
  ∏ j, (K j).val (Fin.cons (α := fun _ => X) x z j) (Fin.snoc (α := fun _ => X) z y j)

private theorem open_measurable {n : ℕ} (K : Fin (n+1) → Bounded X) (x y : X) : Measurable (openProduct K x y) := by
  unfold openProduct
  apply Finset.measurable_prod _; intro i _
  have hl : Measurable (fun z : Fin n → X => Fin.cons (α := fun _ => X) x z i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [measurable_const]
    · simpa using (measurable_pi_apply j : Measurable (fun v : Fin n → X => v j))
  have hr : Measurable (fun z : Fin n → X => Fin.snoc (α := fun _ => X) z y i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [measurable_const]
    · simpa using (measurable_pi_apply j : Measurable (fun v : Fin n → X => v j))
  exact (K i).measurable.comp (hl.prodMk hr)

private theorem open_bound {n : ℕ} (K : Fin (n+1) → Bounded X) (x y : X) (z : Fin n → X) :
    ‖openProduct K x y z‖ ≤ ∏ i, (K i).bound := by
  unfold openProduct
  rw [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => (K j).bounded _ _)

private theorem integral_cons {n : ℕ} {f : (Fin (n+1) → X) → ℂ}
    (hi : Integrable f (Measure.pi (fun _ => μ))) :
    (∫ z, f z ∂(Measure.pi (fun _ => μ))) =
      ∫ x, ∫ z, f (Fin.cons x z) ∂(Measure.pi (fun _ => μ)) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have he (v : X × (Fin n → X)) : e.symm v = Fin.cons v.1 v.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  calc
    _ = ∫ v : X × (Fin n → X), f (e.symm v) ∂(μ.prod (Measure.pi (fun _ => μ))) := (h.integral_comp' f).symm
    _ = _ := by
      have hv : Integrable (fun v : X × (Fin n → X) => f (e.symm v)) (μ.prod (Measure.pi (fun _ => μ))) := h.integrable_comp_of_integrable hi
      rw [integral_prod _ hv]
      simp only [he]

theorem kernel_word_position {n : ℕ} (K : Fin (n+1) → Bounded X) (x y : X) :
    (kernelWord μ n K).val x y = ∫ z, openProduct K x y z ∂(Measure.pi (fun _ => μ)) := by
  induction n generalizing x with
  | zero =>
    rw [integral_unique]
    simp [kernelWord,openProduct,Fin.snoc_zero,measureReal_def,Measure.pi_empty_univ]
  | succ n ih =>
    rw [integral_cons μ ((integrable_const _).mono' (open_measurable K x y).aestronglyMeasurable
      (ae_of_all _ (open_bound K x y)))]
    change (∫ u, (K 0).val x u * (kernelWord μ n (fun j => K j.succ)).val u y ∂μ) = _
    apply integral_congr_ae
    apply ae_of_all; intro u
    dsimp only
    rw [ih,←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all; intro z
    simp only [openProduct,Fin.prod_univ_succ,←Fin.cons_snoc_eq_snoc_cons,Fin.cons_zero,Fin.cons_succ]

def cycleSlot (P N : Bounded X) (j : ℕ) : Bounded X := if j % 2 = 0 then P else N

private theorem two_steps (P N : Bounded X) (j : ℕ) : cycleSlot P N (j+1+1) = cycleSlot P N j := by
  unfold cycleSlot
  split_ifs <;> first | rfl | omega

private theorem odd_word (P N : Bounded X) (n : ℕ) :
    kernelWord μ (2*n) (fun j => cycleSlot P N j) = oddChain μ P N n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sew μ P (sew μ N (kernelWord μ (2*n) (fun j => cycleSlot P N (j.val+1+1)))) = _
    simp only [two_steps,ih,oddChain]

private theorem swap_slot (P N : Bounded X) (j : ℕ) : cycleSlot N P (j+1) = cycleSlot P N j := by
  unfold cycleSlot
  split_ifs <;> first | rfl | omega

private theorem cycle_word (P N : Bounded X) (n : ℕ) :
    kernelWord μ (2*n+1) (fun j => cycleSlot N P j) = sew μ N (oddChain μ P N n) := by
  change sew μ N (kernelWord μ (2*n) (fun j => cycleSlot N P (j.val+1))) = _
  simp only [swap_slot,odd_word]

theorem closed_cycle_vertex_integral (P N : Bounded X) (n : ℕ) :
    (∫ x, ∫ y, (oddChain μ P N n).val x y * N.val y x ∂μ ∂μ) =
      ∫ v : Fin (2*n+2) → X, ∏ j : Fin (2*n+2), (cycleSlot N P j).val (v j) (v (finRotate _ j))
        ∂(Measure.pi (fun _ => μ)) := by
  let O := oddChain μ P N n
  have hi : Integrable (fun z : X × X => O.val z.1 z.2 * N.val z.2 z.1) (μ.prod μ) :=
    (integrable_const (O.bound*N.bound)).mono' (O.measurable.mul (N.measurable.comp measurable_swap)).aestronglyMeasurable
      (ae_of_all _ fun z => (norm_mul_le _ _).trans <| mul_le_mul (O.bounded _ _) (N.bounded _ _) (norm_nonneg _) O.nonneg)
  have hf : Measurable (fun v : Fin (2*n+2) → X => ∏ j : Fin (2*n+2), (cycleSlot N P j).val (v j) (v (finRotate _ j))) :=
    Finset.measurable_prod _ (fun i _ => (cycleSlot N P i).measurable.comp
      (show Measurable (fun v : Fin (2*n+2) → X => (v i,v (finRotate _ i))) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply _)))
  have hfi : Integrable (fun v : Fin (2*n+2) → X => ∏ j : Fin (2*n+2), (cycleSlot N P j).val (v j) (v (finRotate _ j))) (Measure.pi (fun _ => μ)) :=
    (integrable_const (∏ j : Fin (2*n+2), (cycleSlot N P j).bound)).mono' hf.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [norm_prod]; exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => (cycleSlot N P j).bounded _ _))
  rw [integral_integral_swap hi,integral_cons μ hfi]
  apply integral_congr_ae
  apply ae_of_all; intro x
  change (∫ y, O.val y x * N.val x y ∂μ) = _
  simp_rw [mul_comm (O.val _ _) (N.val _ _)]
  change (sew μ N (oddChain μ P N n)).val x x = _
  rw [←cycle_word, kernel_word_position]
  apply integral_congr_ae
  apply ae_of_all; intro z
  apply Finset.prod_congr rfl; intro j _
  change (cycleSlot N P j).val _ (Fin.snoc (α := fun _ => X) z x j) = (cycleSlot N P j).val _ (Fin.cons (α := fun _ => X) x z (finRotate _ j))
  congr 1
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp
  · simp

end UV.SectorPlane.SlabKernel

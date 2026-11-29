import UV.ContinueTwoBandGradedRouting

/-! Open charged lines are rooted at their external momentum. The
matrix coefficient uses normalized incoming and outgoing slot vectors,
and includes all the original shifted resolvents and Wilson contacts.
The word of length zero is allowed. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {ι Q S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Q]
attribute [local instance] gradedSlotMeasurable gradedSlotBorel
local notation "Slot" => EuclideanSpace ℂ ι
local notation "slotOp" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

structure GradedOpenWord (ι Q S : Type*) [Fintype ι] [MeasurableSpace Q] where
  length : ℕ
  carrier : GradedCarrierRoute Q S
  vertices : GradedVertexWord S
  base : S → Spatial
  initialTime : Q → ℝ
  measurable : Measurable initialTime
  bra : S → UnitVector (EuclideanSpace ℂ ι)
  ket : S → UnitVector (EuclideanSpace ℂ ι)

def GradedOpenWord.product (L : GradedOpenWord ι Q S) (M : GradedMatterModel ι) (q : Q) (s : S) (n : ℕ) :=
  gradedMixedProduct (fun j => M.carrier (L.base s + L.carrier.shift j s))
    (fun j => L.vertices.vertex M.symbol j s (L.base s)) M.mass
    (fun j => L.carrier.frequency j q) (L.initialTime q) n

def GradedOpenWord.value (L : GradedOpenWord ι Q S) (M : GradedMatterModel ι) (q : Q) (s : S) : ℂ :=
  ⟪(L.bra s).val, slotOp (L.product M q s L.length) (L.ket s).val⟫_ℂ

variable [Nonempty ι]

theorem GradedOpenWord.uniform (L : GradedOpenWord ι Q S) (M : GradedMatterModel ι) (q : Q) (s : S) :
    ‖L.value M q s‖ ≤ ∏ j ∈ range L.length, M.mass⁻¹*L.vertices.cap M.symbol j := by
  have h (n : ℕ) : ‖L.product M q s n‖ ≤ ∏ j ∈ range n, M.mass⁻¹*L.vertices.cap M.symbol j := by
    induction n with
    | zero => simp [product,gradedMixedProduct]
    | succ n ih =>
      have hr := ((M.carrier (L.base s+L.carrier.shift n s)).resolvent_bound M.mass_pos (L.initialTime q+L.carrier.frequency n q)).trans
        (twoBand_resolvent_bound M.mass_pos 0 _).2
      have hv := L.vertices.vertex_bound M n s (L.base s)
      have hh := mul_le_mul hr hv (norm_nonneg _) (inv_nonneg.mpr M.mass_pos.le)
      rw [prod_range_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih ((norm_mul_le _ _).trans hh) (norm_nonneg _) ((norm_nonneg _).trans ih))
  apply (norm_inner_le_norm _ _).trans
  rw [(L.bra s).property,one_mul]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [(L.ket s).property,mul_one]
  exact h _

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

omit [Nonempty ι] in
theorem GradedOpenWord.measurable_value (L : GradedOpenWord ι Q S) (M : GradedMatterModel ι)
    {idx : Q → S} (hidx : Measurable idx) : Measurable (fun q => L.value M q (idx q)) := by
  let A := fun j s => M.carrier (L.base s+L.carrier.shift j s)
  let V := fun j s => L.vertices.vertex M.symbol j s (L.base s)
  have hR (j) : Measurable (fun q => (A j (idx q)).resolvent M.mass (L.initialTime q+L.carrier.frequency j q)) :=
    graded_resolvent_measurable (A j) M.mass_pos hidx (L.measurable.add (L.carrier.measurable j))
  have hV (j) := (measurable_of_countable (V j)).comp hidx
  have hh (n : ℕ) : Measurable (fun q => L.product M q (idx q) n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact ih.mul ((hR n).mul (hV n))
  have hbra := (measurable_of_countable (fun s => (L.bra s).val)).comp hidx
  have hket := (measurable_of_countable (fun s => (L.ket s).val)).comp hidx
  have hOp : Continuous (fun a : Matrix ι ι ℂ => slotOp a) :=
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv).continuous
  have hAction : Continuous (fun p : (Slot →L[ℂ] Slot) × Slot => p.1 p.2) := by fun_prop
  exact continuous_inner.measurable.comp (hbra.prodMk (hAction.measurable.comp ((hOp.measurable.comp (hh L.length)).prodMk hket)))

end UV.SectorPlane

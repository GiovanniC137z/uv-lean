import UV.CTOpenInverse

/-! An open row carries a uniformly bounded measurable function of the
transfers. This accounts for its last resolvent even at zero marks. -/
noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

attribute [local instance] rootedSlotMeasurable rootedSlotBorel

def CTBound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (f : Q → E) :=
  Measurable f ∧ ∃ C : ℝ, ∀ q, ‖f q‖ ≤ C

namespace CTBound

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {f g : Q → E}

omit [BorelSpace E] [SecondCountableTopology E] in
theorem const (v : E) : CTBound (fun _ : Q => v) := ⟨measurable_const, ‖v‖, fun _ => le_rfl⟩

theorem add (hf : CTBound f) (hg : CTBound g) : CTBound (fun q => f q + g q) := by
  obtain ⟨a,c,h⟩ := hf
  obtain ⟨b,d,l⟩ := hg
  exact ⟨a.add b,c+d,fun q => (norm_add_le _ _).trans (add_le_add (h q) (l q))⟩

omit [SecondCountableTopology E] in
theorem neg (hf : CTBound f) : CTBound (fun q => -f q) :=
  ⟨hf.1.neg, hf.2.choose,fun q => (norm_neg _).trans_le (hf.2.choose_spec q)⟩

theorem sum {I : Type*} (S : Finset I) {F : I → Q → E} (h : ∀ i, CTBound (F i)) :
    CTBound (fun q => ∑ i ∈ S, F i q) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem mul {R : Type*} [NormedRing R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] {u v : Q → R} (hu : CTBound u) (hv : CTBound v) :
    CTBound (fun s => u s * v s) := by
  obtain ⟨a,c,h⟩ := hu
  obtain ⟨b,d,l⟩ := hv
  exact ⟨a.mul b,c*d,fun q => (norm_mul_le _ _).trans
    (mul_le_mul (h q) (l q) (norm_nonneg _) ((norm_nonneg _).trans (h q)))⟩

theorem smul [NormedSpace ℂ E] {u : Q → ℂ} (hu : CTBound u) (hf : CTBound f) :
    CTBound (fun q => u q • f q) := by
  obtain ⟨a,c,h⟩ := hu
  obtain ⟨b,d,l⟩ := hf
  exact ⟨a.smul b,c*d,fun q => (norm_smul _ _).trans_le
    (mul_le_mul (h q) (l q) (norm_nonneg _) ((norm_nonneg _).trans (h q)))⟩

end CTBound

variable {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ}
theorem open_vertex [Nonempty ι] {F : CTField Q Mat}
    (h : CTCombination (ctVertex H) F) {x : Q → RootMomentum} (hx : Measurable x) :
    CTBound (fun q => F q (x q)) := by
  induction h with
  | zero => exact .const _
  | atom w =>
    cases w with
    | none => exact .const _
    | some w =>
      exact ⟨(w.measurable H.symbol).comp (measurable_id.prodMk hx),SchwartzMap.seminorm ℝ 0 w.order H.symbol,
        fun q => (w.uniform H.symbol q).1 _⟩
  | add _ _ ha hb => exact ha.add hb
  | scale u hu c hc _ ih => exact CTBound.smul (u:=u) ⟨hu,c,hc⟩ ih

end UV.SectorPlane

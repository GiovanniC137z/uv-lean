import UV.ZeroBoxOpen

/-! Finite sums, products and unit slot matrix elements for open charged components. The estimates require continuity only at regular routed momenta. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator SchwartzMap ComplexInnerProductSpace
variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable {E : Type} {q : Z → E → V}

variable {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] {f g : Z → D} {R : Type*} [NormedRing R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  {a b : Z → R}

omit [BorelSpace D] [SecondCountableTopology D] in
theorem Regular.const (d : D) : Regular q (fun _ => d) := ⟨.const d,fun _ _ => continuousAt_const⟩

theorem Regular.add (h : Regular q f) (k : Regular q g) : Regular q (fun z => f z+g z) :=
  ⟨h.1.add k.1,fun z hz => (h.2 z hz).add (k.2 z hz)⟩

omit [SecondCountableTopology D] in
theorem Regular.neg (h : Regular q f) : Regular q (fun z => -f z) :=
  ⟨h.1.neg,fun z hz => (h.2 z hz).neg⟩

theorem Regular.mul (h : Regular q a) (k : Regular q b) : Regular q (fun z => a z*b z) :=
  ⟨h.1.mul k.1,fun z hz => (h.2 z hz).mul (k.2 z hz)⟩

theorem Regular.smul [NormedSpace ℂ D] {u : Z → ℂ} (h : Regular q u) (k : Regular q f) :
    Regular q (fun z => u z • f z) :=
  ⟨h.1.smul k.1,fun z hz => (h.2 z hz).smul (k.2 z hz)⟩

theorem Regular.sum {J : Type*} {F : J → Z → D} (U : Finset J) (h : ∀ j,Regular q (F j)) :
    Regular q (fun z => ∑ j∈U,F j z) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i U hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Regular.prod {J : Type*} {F : J → Z → ℂ} (U : Finset J) (h : ∀ j,Regular q (F j)) :
    Regular q (fun z => ∏ j∈U,F j z) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i U hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

local notation "Slot" => EuclideanSpace ℂ ι

def unitEntry (b c : Z → UnitVector Slot) (M : Z → Mat) (z : Z) : ℂ :=
  ⟪(b z).val,Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) (M z) (c z).val⟫

theorem Regular.entry {M : Z → Mat} (h : Regular q M)
    {b c : Z → UnitVector Slot} (hb : Regular q (fun z => (b z).val))
    (hc : Regular q (fun z => (c z).val)) : Regular q (unitEntry b c M) := by
  obtain ⟨hM,K,hK⟩ := h.1
  have hOp : Continuous (fun A : Mat => Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) A) :=
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv).continuous
  have act : Continuous (fun v : (Slot →L[ℂ] Slot) × Slot => v.1 v.2) := by fun_prop
  refine ⟨⟨continuous_inner.measurable.comp (hb.1.1.prodMk
    (act.measurable.comp ((hOp.measurable.comp hM).prodMk hc.1.1))),K,fun z => ?_⟩,?_⟩
  · apply (norm_inner_le_norm _ _).trans
    rw [(b z).property,one_mul]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [(c z).property,mul_one]
    exact hK z
  intro z hz
  have h₁ := (hOp.tendsto _).comp (h.2 z hz).tendsto
  have h₂ := (act.tendsto _).comp (h₁.prodMk_nhds (hc.2 z hz).tendsto)
  exact (continuous_inner.tendsto _).comp ((hb.2 z hz).tendsto.prodMk_nhds h₂)

end UV.BoxLimit
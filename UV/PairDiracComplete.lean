import UV.PairDiracModes
import UV.PairDiracAssembly

/-! Assemble arbitrary complete vertices, before the photon
integration. Each incidence belongs to a unique vertex. The product
of signed lengths is taken over precisely the closed incidences. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {L a : ℝ} (d : ℕ) (hL : 0<L) (ha : 0<a) (P : V → Spin →L[ℂ] ℂ)
    (home : ι → V) (s : V → Bool)

def labels (v : V) := Finset.univ.filter (fun i => home i=v)
def factors (x : Data ι) := ∏ i,(gain (s (home i)) (lengthAt x i):ℂ)
def productValue (x : Data ι) (p : V → Momentum) :=
  ∏ v,complete d hL ha (P v) (labels home v) (s v) (x,p v)

omit [DecidableEq ι] in
theorem partition_legs (x : Data ι) :
    (∏ v,radial (labels home v) (s v) x)=factors home s x := by
  unfold factors
  rw [← Finset.prod_fiberwise Finset.univ home]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ h =>
    by rw [(Finset.mem_filter.mp h).2]

abbrev Charges (s : V → Bool) := ∀ v,sample (s v)
abbrev chargedMeasure := Measure.pi (fun v => measureAt (s v))

def realizesAll (F : Data ι × (V → Momentum) → Charges s → ℂ) :=
  Bound (chargedMeasure s) F ∧ ((∀ v,s v=true) → Limit (chargedMeasure s) F) ∧
    ∀ x p,productValue d hL ha P home s x p =
      factors home s x * (∫ y,F (x,p) y ∂chargedMeasure s)

theorem completion (hn : ∀ v,enough (s v) (labels home v)) :
    ∃ F,realizesAll d hL ha P home s F := by
  choose H hH using (fun v => vertex_model d hL ha (P v) (labels home v) (s v) (hn v))
  let g := fun v (z : Data ι × (V → Momentum)) => (z.1,z.2 v)
  let U := fun v (z : Data ι × (V → Momentum)) => H v (g v z)
  have hb (v) : Bound (measureAt (s v)) (U v) :=
    bound_pull (hH v).1 (g:=g v) (by unfold g;fun_prop)
  refine ⟨assemble U,vertex_bound hb,fun hc => vertex_limit (fun v => ?_),fun x p => ?_⟩
  · have ht := (hH v).2.1 (hc v)
    unfold Limit at ht
    exact ht.comp (show Continuous (g v) by unfold g;fun_prop)
  · have he (v) := (hH v).2.2 (x,p v)
    unfold productValue
    simp_rw [he]
    rw [Finset.prod_mul_distrib,partition_legs]
    unfold assemble chargedMeasure
    rw [integral_fintype_prod_eq_prod (fun v y => U v (x,p) y)]

end UV.PairPlane.Diagonal

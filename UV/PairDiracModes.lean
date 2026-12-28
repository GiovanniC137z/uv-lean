import UV.PairDiracClosed
import UV.PairDiracOpenBoundary
import UV.PairDiracKinetic
import UV.PairDiracCancel

/-! One label per source incidence. Open legs use the inverse of the
same kinetic operator. The closed coefficients carry one signed
length per incidence and use the proper-time measure. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
def sample : Bool → Type
  | true => ℝ × ℝ × Momentum
  | false => ℝ
instance sampleSpace : (b : Bool) → MeasurableSpace (sample b)
  | true => inferInstanceAs (MeasurableSpace (ℝ × ℝ × Momentum))
  | false => inferInstanceAs (MeasurableSpace ℝ)

def measureAt : (b : Bool) → Measure (sample b)
  | true => closedMeasure
  | false => volume (α:=ℝ)

instance sampleSigma : (b : Bool) → SigmaFinite (measureAt b)
  | true => inferInstanceAs (SigmaFinite closedMeasure)
  | false => inferInstanceAs (SigmaFinite (volume (α:=ℝ)))

variable {ι : Type} [DecidableEq ι] {L a : ℝ} (d : ℕ) (hL : 0<L) (ha : 0<a)
    (P : Spin →L[ℂ] ℂ) (S : Finset ι)
abbrev EndpointData (ι : Type) := Data ι × Momentum

def radial (c : Bool) (x : Data ι) := ∏ i∈S,(gain c (lengthAt x i) : ℂ)

def complete (s : Bool) (x : EndpointData ι) :=
  if s then P (∫ t,charged d L (2*a) S x.1 t ∂dt)
  else P (((a:ℂ)⁻¹^S.card) • rowValue (.charged _ (open_frame d hL ha)) (pol x.1)
    (rescale a x.1) S (a⁻¹ • x.2))

def enough (s : Bool) (S : Finset ι) := if s then 2≤S.card else S≠∅

def models (s : Bool) (H : EndpointData ι → sample s → ℂ) :=
  Bound (measureAt s) H ∧ (s=true → Limit (measureAt s) H) ∧
  ∀ x,complete d hL ha P S s x = radial S s x.1 * (∫ w,H x w ∂measureAt s)

theorem open_model [Fintype ι] (hS : S≠∅) :
    ∃ H,models d hL ha P S false H := by
  let hf := open_frame d hL ha
  refine ⟨fun x w => P (chainDensity hf a S x w),open_element hf a hS P,
    fun h => Bool.noConfusion h,fun x => ?_⟩
  obtain ⟨_,_,hb⟩ := chain_cost hf a hS
  simp only [complete,Bool.false_eq_true,if_false,radial,gain,Complex.ofReal_one,
    Finset.prod_const_one,one_mul,measureAt]
  change _=∫ w : ℝ,P (chainDensity hf a S x w)
  rw [P.integral_comp_comm (hb x).1,chain_value _ _ hS]

theorem closed_model [Fintype ι] (hS : 2≤S.card) :
    ∃ H,models d hL ha P S true H := by
  obtain ⟨A,hA⟩ := closed_vertex d hL (show 0<2*a by positivity) S hS
  have h := element_uniform P (fiber_pull (T:=Prod.fst (β:=Momentum))
    hA.1 measurable_fst continuous_fst)
  refine ⟨fun x w => P (A x.1 w),h.1,fun _ => h.2,fun x => ?_⟩
  simp only [complete,if_true,radial,gain,←Complex.ofReal_prod,measureAt]
  change _= Complex.ofReal (∏ i∈S,lengthAt x.1 i)*(∫ w : ℝ × ℝ × Momentum,P (A x.1 w) ∂closedMeasure)
  rw [(hA.2 x.1).2,P.integral_comp_comm (fiber_int hA.1 _),
    ←real_spin,map_smul,smul_eq_mul]

theorem vertex_model [Fintype ι] (s : Bool) (hS : enough s S) :
    ∃ H,models d hL ha P S s H := by
  cases s
  · exact open_model d hL ha P S hS
  · exact closed_model d hL ha P S hS

end UV.PairPlane.Diagonal

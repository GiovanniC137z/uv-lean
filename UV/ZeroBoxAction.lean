import UV.ZeroBoxEndpoint
import UV.ZeroBoxPolarization
import UV.ZeroBoxCollapse

/-! Assemble every charged component with the same gapped matter operator. The input describes the source, routing and positions of the photon marks. There is no continuity hypothesis on an integrated vertex. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {ι Z L E : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq L]
  [TopologicalSpace Z] [MeasurableSpace Z]
  {v a : ℝ} (M : GradedMatterModel ι) (g : GradedGaugeCutoff v) (q : Z → E → V)

inductive Components (M : GradedMatterModel ι) (l : L → Role) :
    (ℝ → (L → V) → ℂ) → ((L → V) → ℂ) → Prop
  | openLine (h : ∀ i,l i=.free) : Components M l (fun _ _ => 1) (fun _ => 1)
  | cycle {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
      {R : S → ℝ} (hr : Measurable R) (hi : ∀ s,|R s|≤1)
      {A : CTField (S × (L → V)) ℂ}
      (h : Expression M.rooted M.mass R A) (hw : Assembled M.rooted M.mass R l A) :
      Components M l (imageSum μ A) (total μ A)

theorem Components.toVertex {l : L → Role}
    {F : ℝ → (L → V) → ℂ} {f : (L → V) → ℂ} (h : Components M l F f) :
    Vertex M.rooted M.mass l F f := by
  cases h with
  | openLine he => exact .vacant he
  | cycle μ hr hi h hw => exact actual_vertex M.mass_pos μ hr hi h hw

inductive Amplitude (M : GradedMatterModel ι) (g : GradedGaugeCutoff v) (a : ℝ)
    (q : Z → E → V) : (Z → ℂ) → Prop
  | fixed (z : ℂ) : Amplitude M g a q (fun _ => z)
  | unit (b : Z → UnitVector Spatial) (hb : Continuous (fun z => (b z).val)) (i : Fin 3) :
      Amplitude M g a q (fun z => ((b z).val i : ℂ))
  | projection (j : E × Bool) (i : Fin 3) :
      Amplitude M g a q (fun z => (longitudinal
        (point (if j.2 then -q z j.1 else q z j.1)) i : ℂ))
  | readout (p : Z → Spatial) (hp : Continuous p) :
      Amplitude M g a q (fun z => (Real.exp (-(a*‖p z‖)) : ℂ))
  | row {P K : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
      (U : CTRootedSource Z P K) (hS : ∀ i,Continuous (U.shift i))
      (hw : ∀ i j,Continuous (U.weight i j)) (hf : ∀ i j,Flowing (U.vertex i j))
      (e : CTExternal ι Z P K) (hn : ∀ i,Continuous (e.ends.frequency i))
      (hp : ∀ i,Continuous (e.ends.momentum i)) (hx : Continuous e.root)
      (hb : ∀ z,(∀ l,point (q z l)≠0) → ContinuousAt (fun s => (e.bra s).val) z)
      (hc : ∀ z,(∀ l,point (q z l)≠0) → ContinuousAt (fun s => (e.ket s).val) z) :
      Amplitude M g a q ((U.action M.rooted).openCoefficient (M:=M) g a e)
  | add {f h} : Amplitude M g a q f → Amplitude M g a q h →
      Amplitude M g a q (fun z => f z+h z)
  | mul {f h} : Amplitude M g a q f → Amplitude M g a q h →
      Amplitude M g a q (fun z => f z*h z)

variable [BorelSpace Z] [FirstCountableTopology Z]

theorem amplitude_regular (hv : 0<v) (ha : 0<a) (hq : Continuous q)
    {A : Z → ℂ} (h : Amplitude M g a q A) : Regular q A := by
  induction h with
  | fixed z => exact .const z
  | unit b hb i => exact regular_polarization b hb i
  | projection j i => exact regular_longitudinal hq j i
  | readout p hp =>
    have hc : Continuous (fun z => (Real.exp (-(a*‖p z‖)) : ℂ)) := by fun_prop
    refine ⟨⟨hc.measurable,1,fun z => ?_⟩,fun _ _ => hc.continuousAt⟩
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  | row U hS hw hf e hn hp hx hb hc =>
    exact open_node M g hv ha U hS hw hf e hn hp hx hb hc
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

end UV.BoxLimit
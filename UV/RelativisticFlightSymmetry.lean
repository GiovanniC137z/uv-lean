import UV.RelativisticFlightConfig

/-! Independent changes of variables within each labelled shell preserve the exact process law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A:Type} [MeasurableSpace A] [Zero A] (μ:Measure A) [IsFiniteMeasure μ]

def relabel (f:ℕ→A→A) (w:Config A):Config A:=(fun i=>f i (w.1 i),w.2)

theorem relabel_mp {f:ℕ→A→A} (hf:∀ i,MeasurePreserving (f i) μ μ) (hz:∀ i,f i 0=0):
    MeasurePreserving (relabel f) (cloud μ) (cloud μ):=by
  have h:Measurable (relabel f):=Measurable.prodMk (measurable_pi_lambda _ fun i=>
    (hf i).measurable.comp ((measurable_pi_apply _).comp measurable_fst)) measurable_snd
  refine ⟨h,?_⟩
  rw [cloud,Measure.map_sum h.aemeasurable]
  refine congrArg Measure.sum ?_
  funext n
  let g: (Fin n→A)→Fin n→A:=fun x i=>f i (x i)
  have hg:Measurable g:=measurable_pi_lambda _ fun i=>(hf i).measurable.comp (measurable_pi_apply _)
  have me:(block μ n).map g=block μ n:=by
    rw [block,Measure.pi_map_pi (f:=fun i:Fin n=>f i) (μ:=fun _=>μ) (fun i=>(hf i).measurable.aemeasurable)]
    simp_rw [fun i=>(hf i).map_eq]
  have e:relabel f ∘ array n=array n ∘ g:=by
    funext x
    refine Prod.ext (funext fun i=>?_) rfl
    by_cases p:i<n
    · simp [relabel,array,g,p]
    simp [relabel,array,p,hz]
  rw [Measure.map_smul,Measure.map_map h (array_m _),e,←Measure.map_map (array_m _) hg,me]

abbrev Stream (A:Type) := ℕ→Config A
variable (ρ:ℕ→Measure A) [∀ s,IsFiniteMeasure (ρ s)]
def process:Measure (Stream A):=Measure.infinitePi (fun s=>cloud (ρ s))
instance :IsProbabilityMeasure (process ρ):=by unfold process;infer_instance
theorem project (s:ℕ):MeasurePreserving (fun x:Stream A=>x s) (process ρ) (cloud (ρ s)):=
  measurePreserving_eval_infinitePi (fun s=>cloud (ρ s)) s

abbrev Slot:=ℕ×ℕ
def swapAt (f:A→A) (j:Slot) (x:Stream A):Stream A:=
  fun s=>relabel (fun i=>if (s,i)=j then f else id) (x s)

theorem swapAt_mp {f:A→A} (hf:∀ s,MeasurePreserving f (ρ s) (ρ s)) (hz:f 0=0) (j:Slot):
    MeasurePreserving (swapAt f j) (process ρ) (process ρ):=by
  let g:=fun s=>relabel (fun i=>if (s,i)=j then f else id)
  have h:∀ s,MeasurePreserving (g s) (cloud (ρ s)) (cloud (ρ s)):=by
    intro s
    apply relabel_mp
    · intro i
      split
      · exact hf s
      · exact MeasurePreserving.id _
    intro i
    split
    · exact hz
    rfl
  refine ⟨measurable_pi_lambda _ fun s=>(h s).measurable.comp (measurable_pi_apply _),?_⟩
  change Measure.map (fun x s=>g s (x s)) (process ρ)=process ρ
  rw [process,Measure.infinitePi_map_pi (f:=g) (fun s=>cloud (ρ s)) (fun i=>(h i).measurable)]
  simp_rw [fun i=>(h i).map_eq]


end UV.Flight

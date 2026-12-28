import UV.OpticalEndpointBudget

/-! Select the actual integration rule independently at each photon index. The positive half-line has Lebesgue measure, with no finite upper endpoint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product

def branch : Bool→Set ℝ
  | false=>{0}
  | true=>Ioi 0

def etaLaw : Bool→Measure ℝ
  | false=>Measure.dirac 0
  | true=>volume.restrict (Ioi 0)

theorem branch_eta (b : Bool) : normals.restrict (branch b)=etaLaw b := by
  cases b
  · have h : (Measure.dirac (0:ℝ)).restrict {0}=Measure.dirac 0 := by
      ext s m
      rw [Measure.restrict_apply m,Measure.dirac_apply,Measure.dirac_apply]
      by_cases u : (0:ℝ)∈s
      · rw [Set.indicator_of_mem (show (0:ℝ)∈s∩{0} from ⟨u,rfl⟩),Set.indicator_of_mem u]
      · rw [Set.indicator_of_notMem (show (0:ℝ)∉s∩{0} from fun z=>u z.1),Set.indicator_of_notMem u]
    have k : (volume.restrict (Ioi (0:ℝ))).restrict {0}=0 := by
      rw [Measure.restrict_eq_zero,Measure.restrict_apply (measurableSet_singleton _)]
      have a : ({0}:Set ℝ) ∩ Ioi 0=∅ := by ext y; simp; grind
      rw [a,measure_empty]
    rw [normals,branch,etaLaw,Measure.restrict_add,h,k,add_zero]
  · have h : (Measure.dirac (0:ℝ)).restrict (Ioi 0)=0 := by
      rw [Measure.restrict_eq_zero,Measure.dirac_apply]
      simp
    rw [normals,branch,etaLaw,Measure.restrict_add,h,zero_add,
      Measure.restrict_restrict_of_subset (Subset.refl _)]

theorem right_restrict {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] (s : Set B) :
    μ.prod (ν.restrict s)=(μ.prod ν).restrict (univ ×ˢ s) := by
  simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ:=μ) (ν:=ν) univ s)

def lineChoice (b : Bool) := (univ : Set Photon) ×ˢ branch b
theorem branch_law (b : Bool) : beamLaw.restrict (lineChoice b)=photonLaw.prod (etaLaw b) := by
  rw [beamLaw,lineChoice,←right_restrict,branch_eta]

variable {n : ℕ}
def modesLaw (b : Fin n→Bool) := Measure.pi (fun i=>photonLaw.prod (etaLaw (b i)))
def modeChoice (b : Fin n→Bool) := univ.pi (fun i=>lineChoice (b i))

theorem select_modes (b : Fin n→Bool) :
    modesLaw b = (tuples beamLaw n).restrict (modeChoice b) := by
  rw [tuples,modeChoice,Measure.restrict_pi_pi]
  simp only [branch_law,modesLaw]

instance chosen_sigma (b : Fin n→Bool) : SigmaFinite (modesLaw b) := by
  rw [select_modes]
  infer_instance

theorem mode_choice_m (b : Fin n→Bool) : MeasurableSet (modeChoice b) := by
  refine MeasurableSet.univ_pi fun i=>MeasurableSet.prod MeasurableSet.univ ?_
  cases b i
  · exact measurableSet_singleton _
  · exact measurableSet_Ioi

end UV.OpticalMoment

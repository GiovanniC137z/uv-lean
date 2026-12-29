import UV.OpticalEndpointBundlePhase

/-! A charged terminal test on the universal cover. Differentiate in the real holonomy directions with the charge action kept fixed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

open UV.SlabPhoton.Vacuum Rotor


structure ChargedTest (L:ℝ) (s:ℤ) where
  val:Spatial→M.Space
  smooth:ContDiff ℝ ∞ val
  gauge:∀ b k,val (b+(2*π) • omegaTorusInteger k)=M.gaugeAction L (s • k) (val b)

namespace ChargedTest
variable {M} {L:ℝ} {s:ℤ} (v:M.ChargedTest L s) {r:ℕ} (D:Fin r→Fin 3)
def jet (w:Cell) :=
  iteratedFDeriv ℝ r v.val (angleAt w) (fun i=>L • (UV.SlabPhoton.Vacuum.axis (D i)).val)

theorem jet_cont : Continuous (v.jet D) := by
  have e:ContDiff ℝ r v.val:=v.smooth.of_le (by exact_mod_cast le_top)
  exact continuous_eval.comp ((e.continuous_iteratedFDeriv'.comp
    (show Continuous angleAt by unfold angleAt;fun_prop)).prodMk continuous_const)

theorem jet_deck (w:Cell) (k:Site) :
    v.jet D (w+deck k)=M.gaugeAction L (s • k) (v.jet D w) := by
  let U:=(M.gaugeAction L (s • k)).restrictScalars ℝ
  have e : (fun b=>v.val (b+(2*π) • omegaTorusInteger k))=U ∘ v.val :=
    funext fun b=>v.gauge b k
  have a:ContDiff ℝ r v.val:=v.smooth.of_le (by exact_mod_cast le_top)
  unfold jet
  rw [cell_shift,←iteratedFDeriv_comp_add_right,e,
    U.iteratedFDeriv_comp_left a.contDiffAt le_rfl]
  rfl

theorem jet_bound : ∃ C:ℝ,0≤C ∧ ∀ w,‖v.jet D w‖≤C := by
  obtain ⟨C,h⟩:= (isCompact_Icc (a:=(0:Cell)) (b:=1)).bddAbove_image
    (v.jet_cont D).norm.continuousOn
  refine ⟨max C 0,le_max_right ..,fun w=>?_⟩
  let x:Cell:=fun i=>Int.fract (w i)
  let k:Site:=fun i=>⌊w i⌋
  have f:x∈Icc (0:Cell) 1:=⟨fun i=>Int.fract_nonneg _,fun i=>(Int.fract_lt_one _).le⟩
  have eq:w=x+deck k:=funext fun i=>(Int.fract_add_floor (w i)).symm
  rw [eq,v.jet_deck,M.gauge_isometry]
  exact (h (mem_image_of_mem _ f)).trans (le_max_left ..)
end ChargedTest

end Model

end UV.OpticalMoment

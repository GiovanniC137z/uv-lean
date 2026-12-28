import UV.SwitchedProbeVariation
import UV.ExchangeDepthCrossTimes
import UV.ExchangeDepthFourFields

/-! Unfold the three independent lifts. A single period translates the fourth end, with the chosen plaquette at winding zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ}

def startPoint (q : Cross T) (i : Fin 4) := base q + exchangeStarts (shape q) i

def step (L : ℝ) (q : Cross T) (i : Fin 4) :=
  exchangeEdges (shape q) i + (if i=3 then orderedHopLattice L (wind q) else 0)

theorem loop_closes (L : ℝ) (q : Cross T) :
    (∑ i,step L q i)=orderedHopLattice L (wind q) := by
  unfold step
  rw [Finset.sum_add_distrib,exchange_closure]
  simp

theorem zero_step (L : ℝ) {q : Cross T} (h : wind q=0) : step L q=exchangeEdges (shape q) := by
  have e : orderedHopLattice L 0=0 := by ext; simp [orderedHopLattice]
  funext i
  simp [step,h,e]

theorem step_scale (L : ℝ) {q : Cross T} (h : wind q=0) {a : ℝ} {y : ExchangeShape}
    (hy : shape q=a • y) : step L q=fun i => a • exchangeEdges y i := by
  rw [zero_step L h,hy]
  funext i
  fin_cases i <;> simp [exchangeEdges,smul_add]

theorem start_scale {q : Cross T} {a : ℝ} {y : ExchangeShape} (hy : shape q=a • y) :
    startPoint q=fun i => base q+a • exchangeStarts y i := by
  funext i
  rw [startPoint,hy]
  fin_cases i <;> simp [exchangeStarts,smul_add]

theorem join_edges (L : ℝ) (q : Cross T) :
    startPoint q 0+step L q 0=startPoint q 1 ∧
    startPoint q 1+step L q 1=startPoint q 2 ∧
    startPoint q 2+step L q 2=startPoint q 3 ∧
    startPoint q 3+step L q 3=base q+orderedHopLattice L (wind q) := by
  simp [startPoint,step,exchangeStarts,exchangeEdges,add_assoc]

@[fun_prop] theorem start_cont (i : Fin 4) : Continuous (fun q : Cross T => startPoint q i) := by
  fin_cases i <;> simp [startPoint,exchangeStarts] <;> fun_prop

@[fun_prop] theorem step_meas (L : ℝ) (i : Fin 4) : Measurable (fun q : Cross T => step L q i) := by
  have m : Measurable (fun q : Cross T => orderedHopLattice L (wind q)) :=
    (measurable_of_countable (orderedHopLattice L)).comp wind_meas
  fin_cases i <;> simp [step,exchangeEdges] <;> fun_prop

def spatial (L κ : ℝ) (flip : Bool) (q : Cross T) :=
  ∏ i,twoBandDisplacementDensity (sqrt (κ*depth flip q i)) (step L q i)
def crossedPhoton (L : ℝ) (flip : Bool) (q : Cross T) :=
  exchangeHalfVariance (2*π/L) (L^3) (startPoint q) (step L q) (depth flip q) (crossTime flip q)
def crossedProbe (hT : 0<T) (L : ℝ) (B : SlabProbe T) (flip : Bool) (q : Cross T) :=
  ∑ i,probeChord L B (boundedTime hT flip q i) (depth flip q i) (startPoint q i) (step L q i)

theorem spatial_nn (L κ : ℝ) (flip : Bool) (q : Cross T) : 0≤spatial L κ flip q := by
  apply Finset.prod_nonneg
  intro i _
  unfold twoBandDisplacementDensity
  positivity

theorem spatial_meas (L κ : ℝ) (flip : Bool) : Measurable (@spatial T L κ flip) := by
  apply Finset.measurable_prod
  intro i _
  unfold twoBandDisplacementDensity
  fun_prop

theorem crossedPhoton_meas (L : ℝ) (flip : Bool) : Measurable (@crossedPhoton T L flip) :=
  meas_maxwell _ _ (x:=startPoint) (z:=step L) (u:=depth flip) (t:=crossTime flip)
    (fun i => (start_cont i).measurable) (step_meas L) (fun i => (depth_cont flip i).measurable)
    (fun i => (crossTime_cont flip i).measurable)

theorem crossedProbe_meas (hT : 0<T) (L : ℝ) (B : SlabProbe T) (flip : Bool) :
    Measurable (crossedProbe hT L B flip) := by
  apply Finset.measurable_sum
  intro i _
  exact (probe_chord_continuous L B).measurable.comp
    ((((continuous_projIcc (h:=hT.le)).measurable.comp (crossTime_cont flip i).measurable).prodMk
      (depth_cont flip i).measurable).prodMk ((start_cont i).measurable.prodMk (step_meas L i)))

end UV.BandExchange

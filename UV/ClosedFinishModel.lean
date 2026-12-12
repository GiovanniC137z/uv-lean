import UV.ClosedFinishLower
import UV.ClosedReturnHoppingLog
import UV.SwitchedPhotonCurrent
import UV.SwitchedReturnWindingSum
import UV.NeutralTipCoulombModes
/-! The explicit neutral two-hop chart. Count every net winding, take
one centered fundamental cell and unfold the first displacement
z = √r y. Both radii and the intermediate Gauss term use one path. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

abbrev ReturnTimes := ℝ × ℝ
abbrev ReturnMarks := OrderedHopWinding × Spatial × Spatial
abbrev ReturnHistory (T : ℝ) := (ReturnTimes × RadialHistory T) × ReturnMarks

def returnTimes (T : ℝ) := {p:ReturnTimes|0<p.1 ∧ p.1<p.2 ∧ p.2<T}
def returnCell (d : ℝ) := {x:Spatial|∀ i,x i∈Ico (-(π/d)) (π/d)}
def returnTimeLaw (T : ℝ) : Measure ReturnTimes := volume.restrict (returnTimes T)
def returnCellLaw (d : ℝ) := volume.restrict (returnCell d)

theorem return_times_meas (T : ℝ) : MeasurableSet (returnTimes T) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_lt measurable_snd measurable_const))

theorem return_cell_meas (d : ℝ) : MeasurableSet (returnCell d) := by
  unfold returnCell
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (EuclideanSpace.projₗ i (𝕜:=ℝ)).continuous_of_finiteDimensional.measurable

instance return_time_finite (T : ℝ) : IsFiniteMeasure (returnTimeLaw T) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  refine (measure_mono (μ:=volume) ?_).trans_lt ((isCompact_Icc (a:=(0,0)) (b:=(T,T))).measure_lt_top)
  intro x h
  exact ⟨⟨h.1.le,(h.1.trans h.2.1).le⟩,⟨(h.2.1.trans h.2.2).le,h.2.2.le⟩⟩

instance return_cell_finite (d : ℝ) : IsFiniteMeasure (returnCellLaw d) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  refine (measure_mono (μ:=volume) ?_).trans_lt ((isCompact_closedBall (0:Spatial) (3*(π/d))).measure_lt_top)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have b (i) : ‖x i‖^2 ≤ (π/d)^2 := by
    rw [Real.norm_eq_abs,sq_abs]
    exact sq_le_sq' (hx i).1 (hx i).2.le
  have p : 0≤π/d := by linarith [(hx 0).1,(hx 0).2]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  nlinarith [b 0,b 1,b 2]

def returnBase {T : ℝ} (hT : 0<T) (d : ℝ) : Measure (ReturnHistory T) :=
  ((returnTimeLaw T).prod (neutralContinuousRadialLaw hT)).prod
    (Measure.count.prod ((returnCellLaw d).prod volume))

section
variable {T : ℝ}
def firstR (q : ReturnHistory T) := q.1.2.val q.1.1.1
def lastR (q : ReturnHistory T) := q.1.2.val q.1.1.2
def firstLift (q : ReturnHistory T) := sqrt (firstR q) • q.2.2.2
def lastLift (d : ℝ) (q : ReturnHistory T) := orderedHopLattice (2*π/d) q.2.1 - firstLift q
def returnWeight (κ m d : ℝ) (q : ReturnHistory T) :=
  exp (-(2*m*(q.1.1.2-q.1.1.1))) * twoBandDisplacementDensity (sqrt κ) q.2.2.2 *
    twoBandDisplacementDensity (sqrt (κ*lastR q)) (lastLift d q)

def returnLaw (hT : 0<T) (d κ m : ℝ) :=
  (returnBase hT d).withDensity (fun q => ENNReal.ofReal (returnWeight κ m d q))

def timeBump (hT : 0<T) : ContDiffBump (T/4) :=
  ⟨T/16,T/8,by positivity,by linarith⟩

def probeLift {d : ℝ} (b : TransverseMode d) (x z : Spatial) (r : ℝ) :=
  let p := orderedTorusMomentum (fun _ => d) b.winding
  exp (-r*‖p‖)*⟪(b.polarization : Spatial),z⟫ *
    ∫ a in (0:ℝ)..1, cos (⟪p,x⟫+a*⟪p,z⟫)

def returnReadout (hT : 0<T) {d : ℝ} (b : TransverseMode d) (q : ReturnHistory T) :=
  timeBump hT q.1.1.1 * measuredChord b q.2.2.1 q.2.2.2 (firstR q) +
  timeBump hT q.1.1.2 * probeLift b (q.2.2.1+firstLift q) (lastLift d q) (lastR q)

def returnPhoton (d : ℝ) (q : ReturnHistory T) :=
  let f := pairCurrentSpectrum (fun _ => d) (firstR q) (lastR q) 0
    (q.1.1.2-q.1.1.1) q.2.2.1 (firstLift q) (lastLift d q)
  (∑' k, (∫ ν,f k ν)/(2*π))/(2*(2*π/d)^3)

def returnGauss (d : ℝ) (q : ReturnHistory T) :=
  ∫ t in Ioc q.1.1.1 q.1.1.2,
    coulombEnergy (fun _ => d) ((2*π/d)^3) (q.1.2.val t) (firstLift q)

def returnCost (d : ℝ) (q : ReturnHistory T) := returnPhoton d q + returnGauss d q

@[fun_prop] theorem firstR_continuous : Continuous (@firstR T) :=
  continuous_eval.comp ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_fst.fst.fst)
@[fun_prop] theorem lastR_continuous : Continuous (@lastR T) :=
  continuous_eval.comp ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_fst.fst.snd)
@[fun_prop] theorem firstLift_continuous : Continuous (@firstLift T) := by unfold firstLift;fun_prop
@[fun_prop] theorem lastLift_measurable (d : ℝ) : Measurable (@lastLift T d) :=
  ((measurable_of_countable (orderedHopLattice (2*π/d))).comp measurable_snd.fst).sub firstLift_continuous.measurable

theorem return_weight_nonneg (κ m d : ℝ) (q : ReturnHistory T) : 0≤returnWeight κ m d q := by
  unfold returnWeight twoBandDisplacementDensity;positivity

theorem return_weight_measurable (κ m d : ℝ) : Measurable (@returnWeight T κ m d) := by
  unfold returnWeight twoBandDisplacementDensity;fun_prop

set_option maxHeartbeats 500000 in
theorem return_readout_measurable (hT : 0<T) {d : ℝ} (b : TransverseMode d) :
    Measurable (returnReadout hT b) := by
  have a : Continuous (fun p:(Spatial × Spatial) × ℝ => probeLift b p.1.1 p.1.2 p.2) := by
    unfold probeLift
    apply Continuous.mul (by fun_prop)
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry];fun_prop
  have c := (timeBump hT).continuous.measurable
  have one : Measurable (fun q:ReturnHistory T => (q.2.2,firstR q)) := by fun_prop
  have two : Measurable (fun q:ReturnHistory T => ((q.2.2.1+firstLift q,lastLift d q),lastR q)) := by fun_prop
  unfold returnReadout
  apply Measurable.add
  · apply Measurable.mul
    · exact c.comp (show Measurable (fun q:ReturnHistory T => q.1.1.1) by fun_prop)
    simpa only [Function.comp_def] using (measured_chord_continuous b).measurable.comp one
  · apply Measurable.mul
    · exact c.comp (show Measurable (fun q:ReturnHistory T => q.1.1.2) by fun_prop)
    simpa only [Function.comp_def] using a.measurable.comp two

end
end UV.ClosedReturn

import UV.RelativeChordFieldDerivatives
import UV.RelativeChordConstantResponse

/-! Differentiation of the cutoff-free constant-field logarithm on the
locked sector plane, under either momentum counting or continuum volume. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Filter Set Real Metric UV.SectorPlane UV.HeatMaxwell UV.FurtherCurvatureShell
open scoped Topology
open private reciprocalBasis physicalMode physicalMode_injective physicalMode_coe from UV.RelativeChordConstantDeterminant

local instance relativeChordDifferentiatedLogMeasurable : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance relativeChordDifferentiatedLogBorel : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

private theorem integrated_jets {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → EuclideanPlaneMomentum) (hp : Measurable p)
    (mass : Integrable (fun x => ((1+‖p x‖)^6)⁻¹) μ) {m σ : ℝ} (hm : 0<m) (hs : 0<σ)
    (e t : ℝ) (u : ConeUnitDirection) :
    let F := fun x => constantFieldDensity e m σ (p x) u
    Integrable (fun x => F x t) μ ∧
      HasDerivAt (fun s => ∫ x,F x s ∂μ) (∫ x,deriv (F x) t ∂μ) t ∧
      Integrable (fun x => deriv (F x) t) μ ∧
      HasDerivAt (fun s => ∫ x,deriv (F x) s ∂μ) (∫ x,deriv (deriv (F x)) t ∂μ) t ∧
      Integrable (fun x => deriv (deriv (F x)) t) μ := by
  intro F
  let R := |t|+1
  obtain ⟨C,_,bound⟩ := relative_chord_field_derivative_bounds hs hm e u (R:=R) (by dsimp [R]; positivity)
  have inR (s) (h : s∈ball t 1) : |s|≤R := by
    have tri := abs_add_le (s-t) t
    rw [sub_add_cancel] at tri
    rw [mem_ball,Real.dist_eq] at h
    dsimp [R]; linarith
  have I := mass.const_mul C
  have jets s := relative_chord_field_derivatives hs hm e s u
  have cont0 s := ((jets s).2.1.measurable.comp hp).aestronglyMeasurable (μ:=μ)
  have cont1 s := ((jets s).2.2.1.measurable.comp hp).aestronglyMeasurable (μ:=μ)
  have cont2 s := ((jets s).2.2.2.measurable.comp hp).aestronglyMeasurable (μ:=μ)
  have i0 : Integrable (fun x => F x t) μ :=
    I.mono' (cont0 t) (ae_of_all _ (fun x => (bound t (p x) (by dsimp [R]; linarith)).1))
  have d0 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun s x => F x s) (F':=fun s x => deriv (F x) s) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall cont0) i0 (cont1 t)
    (ae_of_all _ (fun x s h => (bound s (p x) (inR s h)).2.1)) I
    (ae_of_all _ (fun x s _ => ((jets s).1 (p x)).1))
  have d1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun s x => deriv (F x) s) (F':=fun s x => deriv (deriv (F x)) s) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall cont1) d0.1 (cont2 t)
    (ae_of_all _ (fun x s h => (bound s (p x) (inR s h)).2.2)) I
    (ae_of_all _ (fun x s _ => ((jets s).1 (p x)).2))
  exact ⟨i0,d0.2,d0.1,d1.2,d1.1⟩

private theorem continuum_packet : Integrable (fun p : EuclideanPlaneMomentum => ((1+‖p‖)^6)⁻¹) := by
  have h := (heatSectorCoordinates.measurePreserving.integrable_comp_emb heatSectorCoordinates.toHomeomorph.measurableEmbedding).2 normal_packet_weight_integrable
  simpa only [Function.comp_def,normalPacketWeight,heatSectorCoordinates.norm_map] using h

private theorem box_packet {d : ℝ} (hd : 0<d) :
    Integrable (fun k : TorusMode => ((1+‖heatSectorCoordinates.symm (boxMomentum d k)‖)^6)⁻¹) Measure.count := by
  let b := reciprocalBasis hd
  obtain ⟨_,_,H⟩ := normal_lattice_packet_weight_shifts b
  have mf : Measurable normalPacketWeight := by unfold normalPacketWeight; fun_prop
  have h : Integrable normalPacketWeight (normalLatticeMeasure b) := by simpa only [add_zero] using (H 0).1
  have hi := (integrable_map_measure mf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp h
  apply integrable_count_iff.mpr
  have sum := (integrable_count_iff.mp hi).comp_injective (physicalMode_injective hd)
  exact sum.congr (fun k => by simp only [Function.comp_apply,physicalMode_coe,normalPacketWeight,LinearIsometryEquiv.norm_map])

/-- The logarithm of the positive ordinary determinant divided by the volume
of the physical cubic position cell. -/
def boxLogDensity (d e m σ : ℝ) (u : ConeUnitDirection) (t : ℝ) :=
  (∑' k,constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u t)/(2*π/d)^4

def continuumLogDensity (e m σ : ℝ) (u : ConeUnitDirection) (t : ℝ) :=
  (∫ p : EuclideanPlaneMomentum,constantFieldDensity e m σ p u t)/(2*π)^4

private theorem count_integral {f : TorusMode → ℝ} (h : Integrable f Measure.count) :
    (∫ k,f k ∂Measure.count)=∑' k,f k := by
  simpa only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] using integral_countable' h

/-- Two differentiations pass through the unweighted Fourier sum at
every real amplitude; the zero mode is included. -/
theorem relative_chord_box_log_derivatives {d m σ : ℝ} (hd : 0<d) (hm : 0<m) (hs : 0<σ)
    (e t : ℝ) (u : ConeUnitDirection) :
    let F := fun k => constantFieldDensity e m σ (heatSectorCoordinates.symm (boxMomentum d k)) u
    let V := (2*π/d)^4
    HasDerivAt (boxLogDensity d e m σ u) ((∑' k,deriv (F k) t)/V) t ∧
      HasDerivAt (deriv (boxLogDensity d e m σ u)) ((∑' k,deriv (deriv (F k)) t)/V) t ∧
      Summable (fun k => ‖deriv (F k) t‖) ∧ Summable (fun k => ‖deriv (deriv (F k)) t‖) := by
  intro F V
  have jets s := integrated_jets Measure.count _ (measurable_of_countable _) (box_packet hd) hm hs e s u
  have val s : HasDerivAt (boxLogDensity d e m σ u) ((∑' k,deriv (F k) s)/V) s := by
    have h := ((jets s).2.1).div_const V
    simpa only [boxLogDensity,count_integral (jets _).1,count_integral (jets _).2.2.1,F,V] using h
  refine ⟨val t,?_,integrable_count_iff.mp (jets t).2.2.1,integrable_count_iff.mp (jets t).2.2.2.2⟩
  rw [show deriv (boxLogDensity d e m σ u)=fun s => (∑' k,deriv (F k) s)/V from funext (fun s => (val s).deriv)]
  simpa only [count_integral (jets _).2.2.1,count_integral (jets _).2.2.2.2,F] using (jets t).2.2.2.1.div_const V

/-- In continuum volume both field derivatives are ordinary derivatives
of the integral of the log density, with absolutely integrable kernel terms. -/
theorem relative_chord_continuum_log_derivatives {m σ : ℝ} (hm : 0<m) (hs : 0<σ)
    (e t : ℝ) (u : ConeUnitDirection) :
    let F := fun p => constantFieldDensity e m σ p u
    let V := (2*π)^4
    HasDerivAt (continuumLogDensity e m σ u) ((∫ p,deriv (F p) t)/V) t ∧
      HasDerivAt (deriv (continuumLogDensity e m σ u)) ((∫ p,deriv (deriv (F p)) t)/V) t ∧
      Integrable (fun p => deriv (F p) t) ∧ Integrable (fun p => deriv (deriv (F p)) t) := by
  intro F V
  have jets s := integrated_jets volume id measurable_id continuum_packet hm hs e s u
  have val s : HasDerivAt (continuumLogDensity e m σ u) ((∫ p,deriv (F p) s)/V) s := (jets s).2.1.div_const V
  refine ⟨val t,?_,(jets t).2.2.1,(jets t).2.2.2.2⟩
  rw [show deriv (continuumLogDensity e m σ u)=fun s => (∫ p,deriv (F p) s)/V from funext (fun s => (val s).deriv)]
  exact (jets t).2.2.2.1.div_const V

end UV.RelativeSoft

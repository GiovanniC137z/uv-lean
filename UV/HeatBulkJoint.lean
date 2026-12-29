import UV.HeatBulkOriented

/-! Joint continuity of the massive thermal pair as the incident momentum, polarization and loop variable vary together. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open UV.FurtherCurvatureShell UV.ThermalTrace UV.MarkedRay
open scoped Matrix.Norms.L2Operator ContDiff Classical
namespace Soft
local notation "V" => OSFourSpace
variable {m a:ℝ} (hm:0<m) (ha:0<a)
local instance : MeasurableSpace DiracMatrix:=borel _
local instance : BorelSpace DiracMatrix:=⟨rfl⟩
local notation "Z" => ConeUnitDirection × V × V

theorem joint_contact {σ : ℝ} (hs : 0<σ) {n : ℕ} (c : ℝ) (a : Fin (n+1) → ℝ) :
    Continuous (fun z : Z => (transferVertex z.1 c a z.2.1).contact σ z.2.2) := by
  obtain ⟨K,_,H⟩ := marked_decay n 0
  let G := fun (z : Z) (t : Fin (n+1) → ℝ) =>
    mark σ (fun _ : Fin (n+1) => lockedUnit z.1) (z.2.2+(c • z.2.1+∑ i,t i • (a i • z.2.1)))
  change Continuous (fun z => ∫ t,G z t ∂twoBandPathFractions (n+1))
  apply continuous_of_dominated (bound:=fun _ => K*σ^n)
  · intro z
    exact (mark_continuous σ _).measurable.comp (by fun_prop) |>.aestronglyMeasurable
  · intro z; exact ae_of_all _ (fun t => by simpa only [G,pow_zero,one_mul] using H σ hs _ _)
  · exact integrable_const _
  · refine ae_of_all _ fun t=>?_
    have h:=((kinetic_smooth σ).of_le (show ((n+1:ℕ):WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).continuous_iteratedFDeriv'
    exact (h.comp (show Continuous (fun z:Z=>z.2.2+(c • z.2.1+∑ i,t i • (a i • z.2.1))) by fun_prop)).eval
      (continuous_pi fun _=>heatSectorCoordinates.continuous.comp (continuous_subtype_val.comp continuous_fst))

theorem joint_block {m σ : ℝ} (hm : 0<m) (hs : 0<σ) {n : ℕ}
    (c : ℝ) (a : Fin (n+1) → ℝ) :
    Continuous (fun z : Z => (transferVertex z.1 c a z.2.1).block m σ z.2.2) := by
  simp only [Vertex.block,heat_leg hm]
  apply Continuous.mul _ (joint_contact hs c a)
  have hc : Continuous (freeDiracPropagator m) := by
    have hn (k : OSFourSpace) : freeDiracNumerator m k= -compressedCliffordVertex k+(m:ℂ) • 1 := by
      simp [freeDiracNumerator,compressedCliffordVertex,neg_smul]
    unfold freeDiracPropagator
    simp_rw [hn]
    apply Continuous.smul
    · apply Continuous.inv₀ (by fun_prop)
      intro x; exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact compressedCliffordVertex.continuous.neg.add continuous_const
  exact hc.comp (by unfold transferVertex; dsimp; fun_prop)


include hm ha in
theorem joint : Continuous (fun z:Z=>thermalResponse m a z.1 z.2.1 z.2.2) := by
  let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.comp ((tr.continuous.comp (joint_block hm ha 0 ![1,-1])).sub
    (tr.continuous.comp ((joint_block hm ha 0 (fun _ : Fin 1 => 1)).mul
      (joint_block hm ha 1 (fun _ : Fin 1 => -1)))))

end Soft
end UV.HeatBulk

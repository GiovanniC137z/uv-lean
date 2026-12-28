import UV.ZeroBoxBend
import UV.ZeroBoxModes
import UV.ZeroBoxChord
import UV.ZeroBoxStep

/-! Carrier shifts and Wilson positions from signed sums of the incident four-momenta. Coefficients may depend on the frozen interpolation and segment parameters, even on repeated incidences. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]
local notation "Args" => S × (L → V)

structure PathData (S L : Type*) [MeasurableSpace S] where
  offset : S → V
  h : Measurable offset
  ratio : L → S → ℝ
  meas : ∀ i,Measurable (ratio i)
  bound : ∀ i,∃ C,∀ s,‖ratio i s‖ ≤ C

def PathData.vec (p : PathData S L) (x : Args) :=
  p.offset x.1 + ∑ j,p.ratio j x.1 • x.2 j

variable (p : PathData S L)

omit [DecidableEq L] in
theorem PathData.vec_meas : Measurable p.vec :=
  (p.h.comp measurable_fst).add (Finset.measurable_sum _ fun i _ =>
    ((p.meas i).comp measurable_fst).smul ((measurable_pi_apply i).comp measurable_snd))

theorem PathData.vec_move (i : L × Fin 4) (t : ℝ) (x : Args) :
    p.vec (step i t x) =
      p.vec x + (t*p.ratio i.1 x.1) • (EuclideanSpace.single i.2 (1:ℝ) : V) := by
  simp only [vec,step,Pi.add_apply,smul_add,Finset.sum_add_distrib,←add_assoc]
  congr 1
  rw [Finset.sum_eq_single i.1]
  · ext j
    simp [nudge,EuclideanSpace.single_apply,mul_comm]
  · intro j _ h
    simp [nudge,h]
  · simp

def PathData.carrier (p : PathData S L) : RootCarrierRoute Args :=
  ⟨[],fun x => orderedPhotonChart (p.vec x),orderedPhotonChart.measurable.comp p.vec_meas⟩

theorem carrier_affine : CarrierAffine step p.carrier := by
  intro i
  let e : V := EuclideanSpace.single i.2 1
  refine ⟨orderedPhotonChart e,fun x => p.ratio i.1 x.1,trivial,
    (p.meas i.1).comp measurable_fst,?_,fun _ _ _ => rfl,?_⟩
  · obtain ⟨C,hC⟩ := p.bound i.1
    exact ⟨C,fun x => hC x.1⟩
  intro t x
  change orderedPhotonChart (p.vec (step i t x))=_
  rw [p.vec_move]
  apply Prod.ext
  · simp only [ordered_photon_chart_time,PiLp.add_apply,PiLp.smul_apply,
      Prod.fst_add,Prod.smul_fst,e,PathData.carrier]
  change spaceProjection _ = spaceProjection _ + _ • spaceProjection _
  rw [map_add,map_smul]

def PathData.hop (p : PathData S L) {k : ℕ} (u : Fin k → UnitVector Spatial) :
    RootWilsonRoute Args :=
  ⟨k,u,fun x => point (p.vec x),fun _ _ => 0,
    measurable_snd.comp (orderedPhotonChart.measurable.comp p.vec_meas),fun _ => measurable_const⟩

theorem hop_affine {k : ℕ} (u : Fin k → UnitVector Spatial) :
    HopAffine step (p.hop u) := by
  refine ⟨?_,fun _ _ _ _ => rfl⟩
  rintro ⟨i,j⟩
  cases j using Fin.cases with
  | zero =>
    refine ⟨(axis 0).val,fun _ => 0,(axis 0).property,measurable_const,
      ⟨0,fun _ => (norm_zero).le⟩,fun _ _ _ => rfl,fun t x => ?_⟩
    ext l
    simp [PathData.hop,p.vec_move,point,ordered_photon_chart_space,EuclideanSpace.single_apply]
  | succ j =>
    refine ⟨(axis j).val,fun x => p.ratio i x.1,(axis j).property,
      (p.meas i).comp measurable_fst,?_,fun _ _ _ => rfl,fun t x => ?_⟩
    · obtain ⟨C,hC⟩ := p.bound i
      exact ⟨C,fun x => hC x.1⟩
    ext l
    simp [PathData.hop,p.vec_move,point,ordered_photon_chart_space,axis,EuclideanSpace.single_apply]

end UV.BoxLimit
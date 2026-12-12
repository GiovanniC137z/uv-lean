import UV.CTRootedVaryGraph
import UV.CTObservedWords
import UV.CTFieldObserve

/-! Uniform graph estimates with internal and external transfers
varying together. Mark arguments may be any measurable functions
of the joint parameters, so coincident or opposite transfers are
included. No independence of the incident fields is used. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

variable {E C S R : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  [MeasurableSpace R] {n : ℕ} {A : E → Fin n → ℝ}

inductive CTJointObservation (R P : Type*) [MeasurableSpace R] [NormedAddCommGroup P] [NormedSpace ℝ P] where
  | normalized (z : ℂ) (k p : R → ThinCurrentPlane) (hk : Measurable k) (hp : Measurable p)
      (e : UnitVector ThinCurrentPlane) (L : CTReadout P)
  | longitudinal (z : ℂ) (k p : R → ThinCurrentPlane) (hk : Measurable k) (hp : Measurable p)
      (L : CTReadout P)
  | observed (u : R → P) (h : CTObserved u)

def CTJointObservation.value (X : ThinCurrentPlane) : CTJointObservation R P → R → P
  | .normalized z k p _ _ e L => fun s => L.value (ctNormalizedMode z (k s) (p s) X e)
  | .longitudinal z k p _ _ L => fun s => L.value (ctRawMode z (k s) (ctAxis (p s)))
  | .observed u _ => u

theorem CTJointObservation.bounded (X : ThinCurrentPlane) (a : CTJointObservation R P) :
    CTObserved (a.value X) := by
  cases a with
  | normalized z k p hk hp e L =>
    exact CTObserved.field L (f := fun s => ctNormalizedMode z (k s) (p s) X e)
      (ct_observe_normalized k p hk hp z e X)
  | longitudinal z k p hk hp L =>
    exact CTObserved.field L (f := fun s => ctRawMode z (k s) (ctAxis (p s)))
      (ct_observe_raw_axis k p hk hp z)
  | observed u hu => exact hu

theorem CTRootedSource.joint_observed (U : CTRootedSource R P K) (H : RootedHopping ι)
    [Nonempty ι] {m : ℝ} (hm : 0<m) (k : K) (X : ThinCurrentPlane)
    {r : R → ℝ} (hr : Measurable r) (hI : ∀ s, r s ∈ Set.Icc (0:ℝ) 1)
    (us : List (R → P)) (hu : ∀ u ∈ us, CTObserved u) :
    let f := fun (s : R) (x : RootMomentum) =>
      U.bareCoefficient H m (us.map (fun u => u s)) k X s x (r s)
    Measurable (fun z : R × RootMomentum => f z.1 z.2) ∧
    ∃ M : ℝ, ∀ s, Integrable (f s) ∧ (∫ x, ‖f s x‖) ≤ M :=
  ct_loop_bounds hm hr (fun s => by rw [abs_of_nonneg (hI s).1]; exact (hI s).2)
    (U.observed_words H hm hr hI k X us hu [])

private theorem ct_joint_section {f : Q × R → RootMomentum → ℂ} (y : Q)
    (h : Measurable (fun z : (Q × R) × RootMomentum => f z.1 z.2)) :
    Measurable (fun z : R × RootMomentum => f (y,z.1) z.2) :=
  h.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem ct_observed_joint_uniform [Nonempty ι] (H : RootedHopping ι)
    {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → Q × S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (U : C → CTRootedSource (Q × S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane)
    (marks : C → List (CTJointObservation (Q × S × (B.Chord → OSFourSpace)) P)) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ M : ℝ, ∀ (y : Q) b,
    let G := UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) =>
      rootedPhotonProduct B line c a b s.2)
      (fun i s x => (U i).bareCoefficient H m
        ((marks i).map (fun j => j.value (X i) (y,s))) (k i) (X i) (y,s) x (r i (y,s)))
    Integrable G ν ∧ (∫ z, ‖G z‖ ∂ν) ≤ M := by
  intro ν
  let us := fun i => (marks i).map (CTJointObservation.value (X i))
  have hu (i) : ∀ u ∈ us i, CTObserved u := by
    intro u h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact j.bounded (X i)
  let F := fun i s x =>
    (U i).bareCoefficient H m ((us i).map (fun u => u s)) (k i) (X i) s x (r i s)
  have h (i) := (U i).joint_observed H hm (k i) (X i) (hr i) (hI i) (us i) (hu i)
  choose M hM using fun i => (h i).2
  have hf := ct_vary_combine c hv ha B line μ (fun i y s => F i (y,s))
    (fun i y => ct_joint_section (f := F i) y (h i).1) M (fun i y s => hM i (y,s))
  simpa only [F,us,List.map_map,Function.comp_def] using hf

end UV.SectorPlane

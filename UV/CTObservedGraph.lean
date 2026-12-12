import UV.CTObservedMarks

/-! Joint absolute integrability for the actual transverse, scalar
and longitudinal observations of the two ends of every photon. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

namespace CTObservation
variable (H : RootedHopping ι) {m v a : ℝ} (c : GradedGaugeCutoff v)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    {r : C → S × (B.Chord → OSFourSpace) → ℝ}
    (U : C → CTRootedSource (S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (D : C → List (CTObservation P E))

def integralKernel (m a : ℝ) (t : C → S × (B.Chord → OSFourSpace) → ℝ) :=
  UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
    (fun i s x => (U i).bareCoefficient H m
      ((D i).map (fun p => unit B b line (X i) p s)) (k i) (X i) s x (t i s))

def directKernel (m a : ℝ) (t : C → S × (B.Chord → OSFourSpace) → ℝ) :=
  UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => ctBareLines B line a b s.2)
    (fun i s x => (U i).bareCoefficient H m
      ((D i).map (read B b line (X i) c s.2)) (k i) (X i) s x (t i s))

theorem sewing (hm : 0<m) (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (he : ctAllEnds (list B b line X D 0)) (z) :
    directKernel H c B b line U k X D m a r z =
    ctExternalFactor (list B b line X D 0) * integralKernel H c B b line U k X D m a r z := by
  have h := ct_bare_sewing_identity (a:=a) H hm c B b line hI U k X
    (list B b line X D z.1.2) (all_ends B b line X D he z.1.2) z
  rw [same_external] at h
  simpa only [ctBareSewing,ctPointGraph,UV.wilsonJointFactors,integralKernel,directKernel,
    list,List.map_map,Function.comp_def,unit,direct] using h

theorem joint [Nonempty ι] (hm : 0<m) (hv : 0<v) (ha : 0<a)
    (μ : Measure S) [IsFiniteMeasure μ]
    (hr : ∀ i, Measurable (r i)) (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (he : ctAllEnds (list B b line X D 0)) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    let F := integralKernel H c B b line U k X D m a r
    let G := directKernel H c B b line U k X D m a r
    Integrable F ν ∧ Integrable G ν ∧ ∀ z, G z = ctExternalFactor (list B b line X D 0) * F z := by
  intro ν F G
  have hp := rooted_photon_product B line c hv ha b
  have h (i) := ct_loop_bounds hm (hr i) (fun s => by rw [abs_of_nonneg (hI i s).1]; exact (hI i s).2)
    ((U i).observed_words H hm (hr i) (hI i) (k i) (X i)
      ((D i).map (unit B b line (X i))) (by
        intro f hf
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
        exact unit_observed B b line (X i) p) [])
  simp only [List.nil_append,List.map_map,Function.comp_def] at h
  choose M hM using fun i => (h i).2
  have hf : Integrable F ν :=
    (UV.wilson_joint_factors_measure (fun _ : C => (volume : Measure RootMomentum))
      (μ.prod (Measure.pi fun _ : B.Chord => volume)) (hp.1.comp measurable_snd) (hp.2.comp_snd μ)
      (fun i => (h i).1) (fun i s => (hM i s).1)
      M (fun i s => (hM i s).2)).1
  have eq : G = fun z => ctExternalFactor (list B b line X D 0) * F z :=
    funext (sewing H c B b line U k X D hm hI he)
  exact ⟨hf,eq.symm ▸ hf.const_mul _,congrFun eq⟩

end CTObservation
end UV.SectorPlane

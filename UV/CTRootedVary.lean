import UV.CTRootedVaryGraph

/-! The same estimate now with the actual selected transverse
connections as the external inputs. At zero momentum the identity
is exact and no division by the vanishing factor is performed. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

variable {E C S R : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  [MeasurableSpace R] {n : ℕ} {A : E → Fin n → ℝ}

omit [MeasurableSpace Q] in
theorem CTRootedSource.bare_observed (U : CTRootedSource R P K) (H : RootedHopping ι)
    {m : ℝ} (hm : 0<m) (k : K) (X : ThinCurrentPlane) (s : R) (x : RootMomentum)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (us : List (CTVaryingMark Q P)) (y : Q) :
    U.bareCoefficient H m (us.map fun u => u.physical X y) k X s x t =
      (us.map fun u => ctSoft (u.momentum y)).prod •
        U.bareCoefficient H m (us.map fun u => u.normalized X y) k X s x t := by
  simpa only [List.map_map,Function.comp_def,CTVaryingMark.physical_eq] using U.bare_soft H hm
    (us.map fun u => (u.momentum y,u.normalized X y)) k X s x ht

theorem ct_observed_uniform [Nonempty ι] (H : RootedHopping ι)
    {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → Q × S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (U : C → CTRootedSource (Q × S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (us : C → List (CTVaryingMark Q P)) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ M : ℝ, ∀ (y : Q) b,
    let G := ctTransferGraph H m c a B line r U k X
      (fun i => (us i).map fun u => u.physical (X i) y) y b
    let F := ctTransferGraph H m c a B line r U k X
      (fun i => (us i).map fun u => u.normalized (X i) y) y b
    let d := (∏ i, ((((us i).map fun u => ctSoft (u.momentum y)).prod : ℝ) : ℂ))
    Integrable F ν ∧ (∫ z, ‖F z‖ ∂ν) ≤ M ∧
      (∀ z, G z = d*F z) ∧ Integrable G ν ∧ (∫ z, ‖G z‖ ∂ν) ≤ ‖d‖*M := by
  intro ν
  let vs := fun i => (us i).map (CTVaryingMark.normalized (X i))
  have hvary (i) : ∀ u ∈ vs i, CTMoving u := by
    intro u hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact a.moving (X i)
  obtain ⟨M,h⟩ := ct_vary_uniform H hm c hv ha B line μ hr hI U k X vs hvary
  refine ⟨M,?_⟩
  intro y b G F d
  have hf : Integrable F ν ∧ (∫ z, ‖F z‖ ∂ν) ≤ M := by
    simpa only [vs,List.map_map,Function.comp_def] using h y b
  have he : G = fun z => d*F z := by
    funext z
    simp only [G,F,d,ctTransferGraph,UV.wilsonJointFactors,
      fun i s x => (U i).bare_observed H hm (k i) (X i) s x (hI i s) (us i) y,
      Complex.real_smul,prod_mul_distrib]
    ring
  refine ⟨hf.1,hf.2,congrFun he,he.symm ▸ hf.1.const_mul _,?_⟩
  simp only [he,norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.2 (norm_nonneg _)

end UV.SectorPlane

import UV.CoherentReflection

/-! Pairwise reversibility supplies a fresh independent draw behind the second position while leaving every other innovation unchanged. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



def assemble (w T : ℝ) (z : Space n × (Fin (h+1) → Space n)) : Fin (h+2) → Space n :=
  let r := flip w T (z.2 0,z.1)
  Fin.cons r.1 (Fin.cons r.2 (tail z.2))

theorem assemble_law (hw : 0<w) (ht : 0≤T) (h n : ℕ) :
    MeasurePreserving (assemble w T) ((stationary w n).prod (innovations w (h+1) n))
      (innovations w (h+2) n) := by
  letI := stationary_probability hw n
  let μ := stationary w n
  have s (m : ℕ) := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0
  have d := (MeasurePreserving.id μ).prod (s h)
  have d' := (MeasurePreserving.id μ).prod (s h).symm
  have v := measurePreserving_prodAssoc μ μ (Measure.pi (fun _ : Fin h => μ))
  have g := ((flip_law hw ht n).comp (Measure.measurePreserving_swap (ν:=μ) (μ:=μ))).prod
    (MeasurePreserving.id (Measure.pi (fun _ : Fin h => μ)))
  have e := (s (h+1)).symm.comp (d'.comp (v.comp (g.comp (v.symm.comp d))))
  convert e using 1
  funext z
  simp [Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,
    MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,assemble]
  exact ⟨rfl,rfl,rfl⟩

theorem assemble_rebase (hw : 0<w) (ht : 0≤T) (x : Space n) (z : Fin (h+1) → Space n) :
    rebase w T (assemble w T (x,z)) = z := by
  have e := congrArg Prod.fst (flip_inv hw ht (z 0,x))
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [rebase,Fin.cons_zero]
    exact e
  · simp [rebase,tail,assemble]

end UV.CoherentVisit

import UV.WilsonChargeConnectedVisits
import UV.ContinueRoughCurvatureCycles

/-! An actual connected dressed charged loop sums over a Fourier-spin label
at each visit. Absolute summation here is at fixed background phases. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Finset Matrix MeasureTheory UV.SectorPlane UV.WilsonSoft
open scoped Topology ComplexInnerProductSpace

variable {I : Type*}

def closedVisitPath (A : I → I → ℂ) {n : ℕ} (k : Fin (n+2) → I) : ℂ :=
  ∏ i,A (k i) (k (i+1))

private def pathEmbedding (s : Finset I) (n : ℕ) : (Fin (n+2) → s) ↪ (Fin (n+2) → I) :=
  ⟨fun k i => k i, fun _ _ h => funext fun i => Subtype.ext (congrFun h i)⟩

private def pathCut (s : Finset I) (n : ℕ) := univ.map (pathEmbedding s n)

private theorem mem_pathCut (s : Finset I) (n : ℕ) (k : Fin (n+2) → I) :
    k∈pathCut s n ↔ ∀ i,k i∈s := by
  constructor
  · intro hk
    obtain ⟨u,_,rfl⟩ := mem_map.mp hk
    exact fun i => (u i).property
  · intro hk
    exact mem_map.mpr ⟨fun i => ⟨k i,hk i⟩,mem_univ _,rfl⟩

private theorem pathCut_exhaustion (n : ℕ) : Tendsto (fun s : Finset I => pathCut s n) atTop atTop := by
  classical
  apply Monotone.tendsto_atTop_atTop
  · intro s t h k hk
    exact (mem_pathCut ..).mpr (fun i => h ((mem_pathCut ..).mp hk i))
  · intro S
    refine ⟨S.biUnion (fun k => univ.image k),?_⟩
    intro k hk
    exact (mem_pathCut ..).mpr (fun i => mem_biUnion.mpr ⟨k,hk,mem_image_of_mem k (mem_univ i)⟩)

variable (A : I→I→ℂ) (hA : Summable (fun p : I×I => ‖A p.1 p.2‖^2))

private def absSection (s : Finset I) : Matrix s s ℝ := fun i j => ‖A i j‖

include hA

open scoped Matrix.Norms.Frobenius in
private theorem cut_frobenius (s : Finset I) :
    ‖absSection A s‖≤Real.sqrt (∑' p : I×I, ‖A p.1 p.2‖^2) := by
  classical
  rw [Matrix.frobenius_norm_def,←Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  simp only [absSection,Real.rpow_two,norm_norm]
  change squareSum (fourierSection A s) ≤ _
  rw [fourier_section_square_sum]
  exact hA.sum_le_tsum _ (fun _ _ => sq_nonneg _)

/-- Different insertions may occur around a single ordered loop. -/
def mixedVisitPath {n : ℕ} (G : Fin (n+2) → I → I → ℂ) (k : Fin (n+2) → I) : ℂ :=
  ∏ i,G i (k i) (k (i+1))

open scoped Matrix.Norms.Frobenius in
omit hA in
private theorem mixed_cut_bound (s : Finset I) {n : ℕ} (G : Fin (n+2) → I → I → ℂ)
    (hg : ∀ i,Summable (fun p : I×I => ‖G i p.1 p.2‖^2)) :
    ∑ k ∈ pathCut s n,‖mixedVisitPath G k‖≤∏ i,Real.sqrt (∑' p : I×I, ‖G i p.1 p.2‖^2) := by
  classical
  let B (i : Fin (n+2)) := absSection (G i) s
  have word := UV.RoughCurvature.cycle_trace_formula B
  rw [pathCut,sum_map]
  simp only [mixedVisitPath,norm_prod]
  change (∑ k : Fin (n+2) → s, ∏ i,B i (k i) (k (i+1)))≤_
  rw [←word]
  exact (le_abs_self _).trans ((UV.RoughCurvature.frobenius_cycle_le B).trans
    (prod_le_prod (fun i _ => norm_nonneg (B i)) (fun i _ => cut_frobenius (G i) (hg i) s)))

omit hA in
theorem mixed_visit_absolute {n : ℕ} (G : Fin (n+2) → I → I → ℂ)
    (hg : ∀ i,Summable (fun p : I×I => ‖G i p.1 p.2‖^2)) :
    Summable (fun k => ‖mixedVisitPath G k‖) ∧
      (∑' k, ‖mixedVisitPath G k‖)≤∏ i,Real.sqrt (∑' p : I×I, ‖G i p.1 p.2‖^2) := by
  have bound (S : Finset (Fin (n+2) → I)) :
      ∑ k∈S,‖mixedVisitPath G k‖≤∏ i,Real.sqrt (∑' p : I×I, ‖G i p.1 p.2‖^2) := by
    obtain ⟨s,hs⟩ := eventually_atTop.mp ((pathCut_exhaustion n).eventually (eventually_ge_atTop S))
    exact (sum_le_sum_of_subset_of_nonneg (hs s le_rfl) (fun _ _ _ => norm_nonneg _)).trans (mixed_cut_bound s G hg)
  have ha := summable_of_sum_le (fun k => norm_nonneg (mixedVisitPath G k)) bound
  exact ⟨ha,ha.tsum_le_of_sum_le bound⟩

/-- Absolute sum over all spin and reciprocal-momentum slots, with a
Hilbert–Schmidt budget for each of the at least two dressed visits. -/
theorem closed_visit_absolute (n : ℕ) :
    Summable (fun k : Fin (n+2) → I => ‖closedVisitPath A k‖) ∧
    (∑' k : Fin (n+2) → I, ‖closedVisitPath A k‖)≤(Real.sqrt (∑' p : I×I, ‖A p.1 p.2‖^2))^(n+2) := by
  simpa only [closedVisitPath,mixedVisitPath,prod_const,card_univ,Fintype.card_fin] using
    mixed_visit_absolute (fun _ : Fin (n+2) => A) (fun _ => hA)

variable [DecidableEq I]

/-- The full operator trace agrees with the absolutely summed ordered paths;
every finite set of paths eventually lies in a genuine Fourier compression. -/
theorem closed_visit_trace (n : ℕ) :
    hsPowerTrace (modeBasis I) (fullMatrixOperator A hA) n =
      ∑' k : Fin (n+2) → I,closedVisitPath A k := by
  let b := modeBasis I
  let T := fullMatrixOperator A hA
  have sq := full_matrix_hilbert_schmidt A hA
  have limit := (hs_power_trace_limit b T (SlabKernel.square_adjoint_columns b T sq) sq n).1
  have paths := ((closed_visit_absolute A hA n).1.of_norm.hasSum.comp (pathCut_exhaustion n))
  apply tendsto_nhds_unique limit
  apply paths.congr
  intro s
  let B := schurSection b s T
  have entries (i j : s) : B i j=A i j := full_matrix_entry A hA i j
  have word := UV.RoughCurvature.cycle_trace_formula (fun _ : Fin (n+2) => B)
  rw [List.ofFn_const,List.prod_replicate] at word
  change (∑ k∈pathCut s n,closedVisitPath A k)=(B^(n+2)).trace
  rw [pathCut,sum_map,word]
  simp only [closedVisitPath,entries]
  rfl

end UV.WilsonCharge

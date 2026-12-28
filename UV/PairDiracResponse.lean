import UV.PairDiracSoft

/-! Finite sums of graph contractions remain quadratic. They can be
assembled at any order into the transverse Maxwell inverse, without
assuming the different perturbative matrices commute. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

theorem local_sum {ι : Type} (U : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ e∈U,ContinuousAt (f e) 0) : ContinuousAt (fun r => ∑ e∈U,f e r) 0 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact continuousAt_const
  | @insert e S he ih =>
    simp only [Finset.sum_insert he]
    exact (h e (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem quadratic_sum {ι : Type} [Fintype ι] (c : ι → ℂ) {f : ι → ℝ → ℂ}
    (h : ∀ i,Quadratic (f i)) : Quadratic (fun r => ∑ i,c i*f i r) := by
  choose g hg using h
  have hc (i) : ContinuousAt (g i).val 0 := (g i).property
  let q := fun r => ∑ i,c i*(g i).val r
  have ht : ContinuousAt q 0 := by
    unfold q
    exact local_sum (f:=fun i r => c i * (g i).val r) Finset.univ (fun i _ => continuousAt_const.mul (hc i))
  refine ⟨⟨q,ht⟩,fun r => ?_⟩
  change _=(r:ℂ)^2*∑ i,c i*(g i).val r
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hg i];ring

theorem massless (selfEnergy : ℕ → Fin 3 → Fin 3 → ℝ → ℂ)
    (h : ∀ n i j,Quadratic (selfEnergy n i j)) :
    ∃ J : ℕ → Transverse,
      (∀ n i j r,selfEnergy n i j r=(r:ℂ)^2*(J n i j).val r) ∧
      treeSeries J*inverseSeries J=1 ∧ inverseSeries J*treeSeries J=1 ∧
      (∀ i,(diagonalResidue J 0 i i).val 0=1) ∧
      ∀ n i j,Tendsto (fun r : ℝ => (r:ℂ)^2*transversePole J n i j r)
        (𝓝[>] 0) (𝓝 ((diagonalResidue J n i j).val 0)) := by
  choose g hg using h
  let J := fun n => Matrix.of (g n)
  exact ⟨J,hg,(formal_inverse J).1,(formal_inverse J).2.1,tree_residue J,pole_limit J⟩

end UV.PairPlane.Diagonal

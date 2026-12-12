import UV.WilsonFinishGraph

/-! The graphwise coefficients at a fixed electric order. The index of
each term may carry the ordering, orientation, sign, symmetry factor,
one-visit split and Wick pairing. Its charged and photon momentum spaces
need not be the same as those of any other term. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Set Finset Filter
open scoped Topology Matrix.Norms.L2Operator

/-- Average the term in the common geometry before taking absolute
values. The same unperturbed relative partition divides every term. -/
def electricGraphTerm {ι : Type} (G : ι → ElectricGraph) (factor : ι → ℂ)
    (m w d : ℝ) (ρ : Fin 4 → ℝ → ℝ) (z : (i : ι) × (G i).Routing) : DiracMatrix :=
  (factor z.1 / (ElectricGraph.normalization m w ρ:ℂ)) •
    (G z.1).averagedRow m w d ρ z.2

/-- Joint summability of any finite list of bare graph terms, at the
physical hopping coefficient, including open chains and boundary ports.
No estimate on the routing maps, conservation filter or total momenta
is needed. The middle equality gives the value with the depth integral
outside the charged and photon sums. The last assertion allows simultaneous
cutoffs on arbitrary subsets of the momenta. -/
theorem wilson_electromagnetic_orders {ι : Type} [Fintype ι]
    (G : ι → ElectricGraph) (factor : ι → ℂ) {m w d : ℝ}
    (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j))
    (hs : ∀ j,Function.support (ρ j) ⊆ Icc (1:ℝ) 2)
    (nonneg : ∀ i x,0≤ρ i x) (positive : ∀ i,0<ρ i (3/2)) :
    let Z := ElectricGraph.normalization m w ρ
    let F := electricGraphTerm G factor m w d ρ
    0<Z ∧ Summable (fun z => ‖F z‖) ∧
    (∑' z,F z) =
      ∑ i,(factor i / (Z:ℂ)) •
        (∫ H : VisitDepth,∑' a,(G i).row m w ρ a H ∂normalizedReturn d) ∧
    ∀ (cut : ℕ → ((i : ι) × (G i).Routing) → ℂ) (B : ℝ),
      (∀ n z,‖cut n z‖≤B) → (∀ z,Tendsto (fun n => cut n z) atTop (𝓝 1)) →
      Tendsto (fun n => ∑' z,cut n z • F z) atTop (𝓝 (∑' z,F z)) := by
  intro Z F
  have term i := (G i).averaged_graph hm hw hd ρ sm hs
  have summ : Summable (fun z => ‖F z‖) := by
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun i => ?_, .of_finite⟩
    simp only [F,electricGraphTerm,norm_smul]
    exact (term i).2.1.mul_left _
  refine ⟨ElectricGraph.normalization_pos hm hw ρ sm hs nonneg positive,summ,?_,?_⟩
  · rw [(summable_norm_iff.mp summ).tsum_sigma,tsum_fintype]
    exact sum_congr rfl (fun i _ => ((term i).2.2.const_smul (factor i / (Z:ℂ))).tsum_eq)
  · intro cut B bd lim
    apply tendsto_tsum_of_dominated_convergence (summ.mul_left B)
    · intro z
      simpa only [one_smul] using (lim z).smul_const (F z)
    · exact .of_forall fun n z => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (bd n z) (norm_nonneg _)

end UV.WilsonCharge

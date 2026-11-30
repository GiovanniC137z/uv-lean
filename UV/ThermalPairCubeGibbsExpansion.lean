import UV.ThermalDuhamelGibbsExpansion
import UV.ThermalDuhamelFreeBasis
import UV.ThermalPairCubeSpectrum
import UV.ThermalPairProjectedScale

/-! Apply the exact trace expansion to the projected magnetic interaction
on the cubic torus, using the same transverse standing modes as the
Gibbs spectral calculation. -/

noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane Duhamel
open scoped ComplexInnerProductSpace

/-- All fixed finite orders refer to one realized cubic-box Gibbs family.
The free heat in the ordered coefficients is that of the physical
occupation basis, and the same projected current is used at every vertex. -/
theorem cube_standing_gibbs_expansion {L m κ r β G : ℝ} (hL : 0<L) (hm : 0<m)
    (hκ : 0<κ) (hr : 0<r) (hβ : 0<β) (hG : 0≤G) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let v := standingMode hd L
    let W := fun g => projectedInteraction (V := L^3) hd (pow_pos hL 3) hκ hr g
      (position L) direction v (standing_modes_orthonormal hd hL)
    ∃ (T₀ : OccupationDynamics d m β 0) (S : (g : ℝ) → OccupationDynamics d m β ((g:ℂ) • W 1))
      (K : Op MatterOccupation),
      let T := occupationInFreeBasis T₀ hd hm hβ
      let Q := fun s => K.comp (occupationGraphHeat T s)
      let a := fun n => ∫ u in simplex n β, diagonalTrace comparisonBasis (insertionWord Q (occupationHeat T) β u)
      (∀ g, W g = (g:ℂ) • W 1) ∧
      (∀ j, K (T.basis j)=((sqrt (1+(T.energy j+T.cost)))⁻¹:ℝ) •
        W 1 ⟨T.basis j,T.photon (T.eigen j).choose⟩) ∧
      ∀ N, ∃ M : ℝ, 0≤M ∧ ∀ (g : ℝ), |g|≤G →
        ∃ R : ℂ,
          R = (-(g:ℂ))^N*(∫ u in simplex N β, diagonalTrace comparisonBasis (insertionWord Q (occupationHeat (S g)) β u)) ∧
          (∑' i, (exp (-β*(S g).energy i):ℂ)) = (∑ n ∈ Finset.range N, (-(g:ℂ))^n*a n)+R ∧
          ‖R‖ ≤ |g|^N*M := by
  intro d hd v W
  let J := fun i => projection d (L^3) κ r (position L) direction (v i)
  let D := projectedInteractionBound (μ := measure L) d (L^3) κ r
  have hD : 0≤D := projectedInteractionBound_nonnegative d (L^3) κ r
  have hJ (j : MaxwellMode) : ‖J j‖≤D :=
    projection_norm hd (pow_pos hL 3) (mul_pos hκ hr) _ ((standing_modes_orthonormal hd hL).norm_eq_one j)
  have hF (j : MaxwellMode) : Fiber (J j) ∧ Fiber (star (J j)) :=
    projection_fibers hd (pow_pos hL 3) (mul_pos hκ hr)
      (position_measurable L) direction_measurable (v j)
  have scale (g : ℝ) : W g = (g:ℂ) • W 1 :=
    projectedInteraction_scale hd (pow_pos hL 3) hκ hr (position L) direction v
      (standing_modes_orthonormal hd hL) g
  let C (g : ℝ) := |g/sqrt 2| *D*(∑' j, budgetWeight d r j)
  have hC (g : ℝ) : 0≤C g :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hD)
      (tsum_nonneg (fun j => by unfold budgetWeight; positivity))
  have bound (g : ℝ) (x : domain d) : ‖W g x‖≤C g*graphSize d (x:MatterOccupation) :=
    operator_bound hd hr g J hD hJ x
  obtain ⟨T₀⟩ := occupationDynamics_exists hd hm hβ 0 (C := 0) le_rfl
    (fun _ => by simp) (fun _ _ => by simp)
  have existsS (g : ℝ) : Nonempty (OccupationDynamics d m β ((g:ℂ) • W 1)) := by
    rw [←scale]
    exact occupationDynamics_exists hd hm hβ (W g) (hC g) (bound g)
      (operator_symmetric hd hr g J hD hJ hF)
  let S (g : ℝ) := Classical.choice (existsS g)
  obtain ⟨K,_,cols,expansion⟩ := occupation_gibbs_expansion
    (occupationInFreeBasis T₀ hd hm hβ) hd hm hβ (hC 1) hG (bound 1)
  refine ⟨T₀,S,K,scale,cols,?_⟩
  intro N
  obtain ⟨M,hM,h⟩ := expansion N
  exact ⟨M,hM,fun g hg => h g hg (S g)⟩

end UV.ThermalPair.Smeared.Interaction.Cube

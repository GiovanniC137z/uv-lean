import UV.ThermalPairInteractionTorus
import UV.ThermalPairProjectedRealization

/-! Fixed-box self-adjoint realization for both complex transverse
traveling polarizations at every nonzero reciprocal momentum. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open MeasureTheory Real
open scoped Topology ComplexInnerProductSpace

/-- The entire mode geometry is instantiated on the three-dimensional
cubic torus. The occupation Hamiltonian realizes the physical projected
interaction, has the free operator domain and a finite Gibbs trace. -/
theorem cube_hamiltonian {L m κ r : ℝ} (hL : 0<L) (hm : 0<m) (hκ : 0<κ) (hr : 0<r) (g : ℝ) :
    let d := 2*π/L
    let hd : 0<d := div_pos (mul_pos (by norm_num) pi_pos) hL
    let W := projectedInteraction hd (pow_pos hL 3) hκ hr g (position L) direction (mode hd L) (modes_orthonormal hd hL)
    ∃ (a : ℝ) (ha : 0<a) (R : MatterOccupation →L[ℂ] MatterOccupation) (hR : Function.Injective R),
      let H := thermalShiftedInverse R hR a
      1≤a ∧ IsSelfAdjoint H ∧ IsCompactOperator R ∧
      (∀ ψ : MatterOccupation, ψ ∈ H.domain ↔
        Memℓp (fun z => (physicalFreeEnergy d m z:ℂ)*ψ z) 2) ∧
      (∀ x : MatterOccupation, ∃ hx : physicalFreeResolvent d m ha x ∈ H.domain,
          H ⟨physicalFreeResolvent d m ha x,hx⟩ =
          x-(a:ℂ) • physicalFreeResolvent d m ha x+W (freeResolventToPhotonDomain d m ha x)) ∧
      (∀ ψ : H.domain, ∃ u : Finset JointOccupation → H.domain,
        (∀ s i, i∉s → (u s:MatterOccupation) i=0) ∧
        Filter.Tendsto (fun s => ((u s:MatterOccupation),H (u s))) Filter.atTop (𝓝 ((ψ:MatterOccupation),H ψ))) ∧
      (∃ cost : ℝ, 0≤cost ∧ ∀ ψ : H.domain,
        Summable (fun z => physicalFreeEnergy d m z*‖(ψ:MatterOccupation) z‖^2) ∧
        (∑' z,physicalFreeEnergy d m z*‖(ψ:MatterOccupation) z‖^2)/2 -
          cost*‖(ψ:MatterOccupation)‖^2 ≤ (⟪(ψ:MatterOccupation),H ψ⟫).re) ∧
      ∀ β : ℝ, 0<β →
      ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ MatterOccupation) (E : ι → ℝ),
        (∀ i, ∃ hi : b i ∈ H.domain, H ⟨b i,hi⟩=(E i:ℂ) • b i) ∧
        Summable (fun i => exp (-(β/2)*E i)) := by
  intro d hd W
  exact projected_occupation_hamiltonian hd hm (pow_pos hL 3) hκ hr g
    (position L) direction (position_measurable L) direction_measurable (mode hd L) (modes_orthonormal hd hL)

end UV.ThermalPair.Smeared.Interaction.Cube

import UV.ThermalPairRealization
import UV.ThermalPairInteractionFibers

/-! Exchange of the abstract relative perturbation for the actual Bochner
projections of the heat-smeared Pauli current. Both species, both photon
polarizations and every nonzero reciprocal photon mode share one space. -/
noncomputable section
namespace UV.ThermalPair.Smeared
open Real MeasureTheory UV.SectorPlane
open scoped Topology ComplexInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def projectedInteractionBound (d V κ r : ℝ) :=
  (μ.real Set.univ+1)*Interaction.currentBound d V κ r

omit [IsFiniteMeasure μ] in
theorem projectedInteractionBound_nonnegative (d V κ r : ℝ) :
    0≤projectedInteractionBound (μ := μ) d V κ r :=
  mul_nonneg (add_nonneg measureReal_nonneg zero_le_one) (sqrt_nonneg _)

/-- Magnetic interaction from the actual torus current and a unit-normalized
transverse spatial mode family. -/
def projectedInteraction {d V κ r : ℝ}
    (hd : 0<d) (hV : 0<V) (hκ : 0<κ) (hr : 0<r) (g : ℝ)
    (p : X → ChargeSpatialMomentum) (u : X → UnitVector ChargeSpatialMomentum)
    (v : MaxwellMode → Lp ℂ 2 μ) (hv : Orthonormal ℂ v) :
    Interaction.domain d →ₗ[ℂ] MatterOccupation :=
  Interaction.operator hd hr g (fun j => Interaction.projection d V κ r p u (v j))
    (projectedInteractionBound_nonnegative d V κ r)
    (fun j => Interaction.projection_norm (p := p) (u := u) hd hV (mul_pos hκ hr) (v j)
      (hv.norm_eq_one j))

/-- At every fixed positive depth, mass and reciprocal spacing, the full
projected magnetic Hamiltonian on the common matter-photon occupation
space is self-adjoint with a compact resolvent and a finite Gibbs trace.
Spatial mode normalization and measurability are explicit inputs. -/
theorem projected_occupation_hamiltonian {d m V κ r : ℝ}
    (hd : 0<d) (hm : 0<m) (hV : 0<V) (hκ : 0<κ) (hr : 0<r) (g : ℝ)
    (p : X → ChargeSpatialMomentum) (u : X → UnitVector ChargeSpatialMomentum)
    (hp : Measurable p) (hu : Measurable u)
    (v : MaxwellMode → Lp ℂ 2 μ) (hv : Orthonormal ℂ v) :
    let W := projectedInteraction hd hV hκ hr g p u v hv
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
  intro W
  let J (j : MaxwellMode) := Interaction.projection d V κ r p u (v j)
  let M := projectedInteractionBound (μ := μ) d V κ r
  have hM : 0≤M := projectedInteractionBound_nonnegative d V κ r
  have hj (j) : ‖J j‖≤M := Interaction.projection_norm hd hV (mul_pos hκ hr) _ (hv.norm_eq_one j)
  let C := |g/sqrt 2| *M*(∑' j,Interaction.budgetWeight d r j)
  have C0 : 0≤C := mul_nonneg (mul_nonneg (abs_nonneg _) hM)
    (tsum_nonneg fun _ => mul_nonneg (exp_pos _).le (by positivity))
  have sym := Interaction.operator_symmetric hd hr g J hM hj
    (fun j => Interaction.projection_fibers hd hV (mul_pos hκ hr) hp hu (v j))
  exact realize_occupation_hamiltonian hd hm W C0
    (Interaction.operator_bound hd hr g J hM hj) sym

end UV.ThermalPair.Smeared

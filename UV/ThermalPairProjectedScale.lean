import UV.ThermalPairProjectedRealization

noncomputable section
namespace UV.ThermalPair.Smeared
open Real MeasureTheory UV.SectorPlane

/-- Real coupling scales the projected operator on its common photon
form domain. This holds after summing the full spatial mode series. -/
theorem projectedInteraction_scale {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hκ : 0<κ) (hr : 0<r)
    (p : X → ChargeSpatialMomentum) (u : X → UnitVector ChargeSpatialMomentum)
    (v : MaxwellMode → Lp ℂ 2 μ) (hv : Orthonormal ℂ v) (g : ℝ) :
    projectedInteraction hd hV hκ hr g p u v hv =
      (g:ℂ) • projectedInteraction hd hV hκ hr 1 p u v hv := by
  let J (j : MaxwellMode) := Interaction.projection d V κ r p u (v j)
  let M := projectedInteractionBound (μ := μ) d V κ r
  have hM : 0≤M := projectedInteractionBound_nonnegative d V κ r
  have hJ (j : MaxwellMode) : ‖J j‖≤M :=
    Interaction.projection_norm hd hV (mul_pos hκ hr) (v j) (hv.norm_eq_one j)
  apply LinearMap.ext
  intro x
  change (∑' j, Interaction.term hd r g J x j)=(g:ℂ) • ∑' j, Interaction.term hd r 1 J x j
  rw [← (Interaction.term_absolute hd hr 1 J hM hJ x).of_norm.tsum_const_smul (g:ℂ)]
  apply tsum_congr
  intro j
  rw [Interaction.term,Interaction.term,smul_smul,←Complex.ofReal_mul]
  congr 2
  ring

end UV.ThermalPair.Smeared

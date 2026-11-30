import UV.ThermalPairPhysicalModeWick
import UV.ThermalPairModeTime

/-! The exact, mode-resolved cubic-box coefficient after integrating the
entire positive time simplex, with the photon Wick value evaluated in
each summand. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real MeasureTheory Smeared Smeared.Interaction

set_option maxHeartbeats 650000 in
/-- The physical free coefficient is the absolutely integrated sum of
the charged-current words times the corresponding transverse photon
Wick values. All times and mode labels are those of the cubic
standing-mode interaction. -/
theorem cube_standing_integrated_wick {L m κ r β : ℝ} (hL : 0<L) (hm : 0<m)
    (hκ : 0<κ) (hr : 0<r) (hβ : 0<β) (g : ℝ)
    (T : OccupationDynamics (2*π/L) m β 0) (K : CARTrace.Op) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let v := Cube.standingMode hd L
    let J := fun j => projection d (L^3) κ r (Cube.position L) Cube.direction (v j)
    let W := projectedInteraction (V := L^3) hd (pow_pos hL 3) hκ hr g
      (Cube.position L) Cube.direction v (Cube.standing_modes_orthonormal hd hL)
    let U := occupationInFreeBasis T hd hm hβ
    (∀ i, K (U.basis i)=((sqrt (1+(U.energy i+U.cost)))⁻¹:ℝ) •
      W ⟨U.basis i,U.photon (U.eigen i).choose⟩) →
    ∀ n : ℕ,
      let F := fun (a : Fin n → MaxwellMode) (u : Fin n → ℝ) => by
        classical
        exact if hu : u∈Duhamel.simplex n β then modeWickCoefficient d m r g J hu a else 0
      Summable (fun a => ∫ u in Duhamel.simplex n β, ‖F a u‖) ∧
        (∫ u in Duhamel.simplex n β, Duhamel.diagonalTrace U.basis
          (Duhamel.insertionWord (fun s => K.comp (occupationGraphHeat U s)) (occupationHeat U) β u)) =
          ∑' a, ∫ u in Duhamel.simplex n β, F a u := by
  classical
  intro d hd v J W U cols n F
  let C := projectedInteractionBound (μ := Cube.measure L) d (L^3) κ r
  have hC : 0≤C := projectedInteractionBound_nonnegative d (L^3) κ r
  have hJ (j : MaxwellMode) : ‖J j‖≤C :=
    projection_norm hd (pow_pos hL 3) (mul_pos hκ hr) _ ((Cube.standing_modes_orthonormal hd hL).norm_eq_one j)
  have hf (j : MaxwellMode) : Fiber (J j) :=
    (projection_fibers hd (pow_pos hL 3) (mul_pos hκ hr) (Cube.position_measurable L)
      Cube.direction_measurable (v j)).1
  have hs (j : MaxwellMode) : (J j).adjoint=J j :=
    Cube.projected_real_selfadjoint (Cube.position L) Cube.direction (v j) (Cube.standing_mode_real hd L j)
  obtain ⟨A,columns,modeTime⟩ := occupation_physical_mode_integral T hd hm hβ hr g J hC hJ K cols
  obtain ⟨s,eq⟩ := modeTime n
  let G (a : Fin n → MaxwellMode) (u : Fin n → ℝ) :=
    Duhamel.diagonalTrace U.basis (occupationHeat U (β-∑ i,u i)*
      Duhamel.word (fun i => (A (a i)).comp (occupationGraphHeat U (u i))))
  have expr (a : Fin n → MaxwellMode) :
      ∀ᵐ u ∂volume.restrict (Duhamel.simplex n β), G a u=F a u := by
    filter_upwards [ae_restrict_mem (Duhamel.simplex_measurable n β)] with u hu
    have applyMode (i : Fin n) (x : MatterOccupation) :
        ∃ hx : CARTrace.freeHeat (hu.1 i).le d m x∈domain d,
          (A (a i)) (occupationGraphHeat U (u i) x)=
            term hd r g J ⟨CARTrace.freeHeat (hu.1 i).le d m x,hx⟩ (a i) := by
      obtain ⟨hx,e⟩ :=
        occupation_graph_mode_apply T hd hm hβ hr g J hC hJ (a i) (A (a i)) (columns (a i)) (hu.1 i) x
      have h : occupationHeat U (u i) = CARTrace.freeHeat (hu.1 i).le d m :=
        occupation_free_heat T hd hm hβ (hu.1 i).le
      change occupationHeat U (u i) x∈domain d at hx
      change _=term hd r g J ⟨occupationHeat U (u i) x,hx⟩ (a i) at e
      revert e hx
      rw [h]
      exact fun hx e => ⟨hx,e⟩
    have calcTrace := (physical_mode_word_wick hβ hd hm g J hf hs a hu
      (fun i => (A (a i)).comp (occupationGraphHeat U (u i))) applyMode).2
    have hzero : occupationHeat U (β-∑ i,u i) = CARTrace.freeHeat (sub_nonneg.mpr hu.2.le) d m :=
      occupation_free_heat T hd hm hβ (sub_nonneg.mpr hu.2.le)
    unfold G F
    rw [dif_pos hu,hzero]
    change Duhamel.diagonalTrace comparisonBasis _ = _
    rw [free_basis_diagonal]
    exact calcTrace
  have int_eq (a : Fin n → MaxwellMode) :
      (∫ u in Duhamel.simplex n β,G a u)=(∫ u in Duhamel.simplex n β,F a u) :=
    integral_congr_ae (expr a)
  have norm_eq (a : Fin n → MaxwellMode) :
      (∫ u in Duhamel.simplex n β,‖G a u‖)=(∫ u in Duhamel.simplex n β,‖F a u‖) :=
    integral_congr_ae ((expr a).mono (fun _ h => congrArg norm h))
  change Summable (fun a => ∫ u in Duhamel.simplex n β, ‖G a u‖) at s
  change _=∑' a,∫ u in Duhamel.simplex n β, G a u at eq
  simpa only [int_eq,norm_eq] using And.intro s eq

end UV.ThermalPair.PhotonTrace

import UV.ThermalDuhamelOccupation

/-! A uniform bound on the quadratic form of the same realized
occupation Hamiltonian. The constant comes from the interaction graph
bound and can be fixed before the coupling is chosen. -/

noncomputable section
namespace UV.ThermalPair.Smeared
open Real
open scoped ComplexInnerProductSpace

variable {d m β : ℝ} {W : Interaction.domain d →ₗ[ℂ] MatterOccupation}

/-- A single graph bound controls the lower form on the exact free
operator domain. The cost is independent of the chosen resolvent shift. -/
theorem OccupationDynamics.lower_of_graph_bound (S : OccupationDynamics d m β W)
    {C : ℝ} (bound : ∀ x, ‖W x‖≤C*Interaction.graphSize d (x:MatterOccupation))
    (x : S.H.domain) :
    (∑' z, physicalFreeEnergy d m z*‖(x:MatterOccupation) z‖^2)/2 -
      ((1+C^2)/2)*‖x‖^2 ≤ (⟪(x:MatterOccupation),S.H x⟫).re := by
  let p := (Submodule.inclusion S.photon) x
  let y : MatterOccupation := S.H x-W p
  let X := fun z => physicalFreeEnergy d m z*‖(x:MatterOccupation) z‖^2
  have hy (z : JointOccupation) : y z=(physicalFreeEnergy d m z:ℂ)*(x:MatterOccupation) z := by
    change (S.H x) z-(W p) z=_
    rw [S.coordinate]
    exact add_sub_cancel_right _ _
  have hform : (∑' z, X z) = (⟪(x:MatterOccupation),y⟫).re := by
    rw [lp.inner_eq_tsum]
    apply HasSum.tsum_eq
    refine (Complex.hasSum_re (lp.summable_inner (𝕜:=ℂ) (x:MatterOccupation) y).hasSum).congr_fun ?_
    intro z
    rw [RCLike.inner_apply,hy,mul_assoc,Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re]
    dsimp only [X]
    rw [Complex.sq_norm]
  have hphoton (z : JointOccupation) : photonEnergy d z*‖(x:MatterOccupation) z‖^2 ≤ X z :=
    mul_le_mul_of_nonneg_right (photon_le_physical d m z) (sq_nonneg _)
  have nn (z : JointOccupation) : 0≤photonEnergy d z*‖(x:MatterOccupation) z‖^2 :=
    mul_nonneg (Interaction.photonEnergy_nonnegative d z) (sq_nonneg _)
  have hx := (S.lower x).1
  have sumBound := (hx.of_nonneg_of_le nn hphoton).tsum_le_tsum hphoton hx
  have hG : Interaction.graphSize d (x:MatterOccupation)^2 ≤ (∑' z, X z)+‖x‖^2 := by
    rw [Interaction.graphSize, sq_sqrt (add_nonneg (tsum_nonneg nn) (sq_nonneg _))]
    exact add_le_add_right sumBound _
  have hpert : -(C*Interaction.graphSize d (x:MatterOccupation)*‖x‖) ≤
      (⟪(x:MatterOccupation),W p⟫).re := by
    have h := (norm_inner_le_norm (𝕜 := ℂ) (x:MatterOccupation) (W p)).trans
      (mul_le_mul_of_nonneg_left (bound p) (norm_nonneg _))
    have habs := (Complex.abs_re_le_norm ⟪(x:MatterOccupation),W p⟫).trans h
    have hlow := (abs_le.mp habs).1
    change -(‖x‖*(C*Interaction.graphSize d (x:MatterOccupation))) ≤ _ at hlow
    simpa only [mul_comm ‖x‖] using hlow
  have hsplit : S.H x=y+W p := (sub_add_cancel ..).symm
  rw [hsplit,inner_add_right,Complex.add_re,←hform]
  change (∑' z, X z)/2 - ((1+C^2)/2)*‖x‖^2 ≤ _
  have hyoung := sq_nonneg (Interaction.graphSize d (x:MatterOccupation)-C*‖x‖)
  nlinarith only [hG,hpert,hyoung]

/-- The comparison cost bounds the entire eigenbasis and supplies a
free-reference estimate for the Gibbs trace at every positive time. -/
theorem OccupationDynamics.gibbs_of_graph_bound (S : OccupationDynamics d m β W)
    {C : ℝ} (bound : ∀ x, ‖W x‖≤C*Interaction.graphSize d (x:MatterOccupation))
    (hd : 0<d) (hm : 0<m) :
    let B := (1+C^2)/2
    (∀ i, 0≤S.energy i+B) ∧ ∀ τ : ℝ, 0<τ →
      Summable (fun i => exp (-τ*S.energy i)) ∧ (∑' i, exp (-τ*S.energy i)) ≤
        exp (τ*B)*(∑' z, exp (-(τ/2)*freeEnergy d m z)) := by
  intro B
  let x (i : S.index) : S.H.domain := ⟨S.basis i,(S.eigen i).choose⟩
  have n (i : S.index) : ‖x i‖=1 := S.basis.orthonormal.norm_eq_one i
  have lower (i : S.index) :
      (∑' z, physicalFreeEnergy d m z*‖S.basis i z‖^2)/2-B≤S.energy i := by
    have h := S.lower_of_graph_bound bound (x i)
    have ei : S.H (x i)=(S.energy i:ℂ) • S.basis i := (S.eigen i).choose_spec
    rw [n i,one_pow,mul_one,ei] at h
    change _ ≤ (⟪S.basis i,(S.energy i:ℂ) • S.basis i⟫).re at h
    rw [inner_smul_right,Complex.re_ofReal_mul,inner_self_eq_norm_sq_to_K,
      S.basis.orthonormal.norm_eq_one] at h
    simpa using h
  let q (i : S.index) (z : FreeOccupation) := ‖⟪comparisonBasis z,S.basis i⟫‖^2*(freeEnergy d m z/2)
  have point (i : S.index) (z : JointOccupation) :
      q i (freeOccupationEquiv z) ≤ (physicalFreeEnergy d m z*‖S.basis i z‖^2)/2 := by
    dsimp only [q]
    rw [comparison_basis_coordinate]
    have le := mul_le_mul_of_nonneg_right (reference_le_physical d m z) (sq_nonneg ‖S.basis i z‖)
    linarith only [le]
  have sm (i : S.index) : Summable (fun z => physicalFreeEnergy d m z*‖S.basis i z‖^2) :=
    (S.lower (x i)).1
  have qs (i : S.index) : Summable (q i) := by
    apply freeOccupationEquiv.summable_iff.mp
    exact ((sm i).div_const 2).of_nonneg_of_le
      (fun z => mul_nonneg (sq_nonneg _) (div_nonneg (free_energy_nonnegative d m _) (by norm_num)))
      (point i)
  have qbound (i : S.index) : (∑' z, q i z)-B≤S.energy i := by
    rw [←freeOccupationEquiv.tsum_eq (q i)]
    have le := (freeOccupationEquiv.summable_iff.mpr (qs i)).tsum_le_tsum (point i) ((sm i).div_const 2)
    rw [tsum_div_const] at le
    exact (sub_le_sub_right le B).trans (lower i)
  refine ⟨fun i => ?_,fun τ hτ => ?_⟩
  · have nn : 0≤∑' z, physicalFreeEnergy d m z*‖S.basis i z‖^2 :=
      tsum_nonneg (fun z => mul_nonneg (physical_nonnegative d m z) (sq_nonneg _))
    linarith only [lower i,nn]
  · have eq (z : FreeOccupation) : -τ*(freeEnergy d m z/2) = -(τ/2)*freeEnergy d m z := by ring
    have sf : Summable (fun z => exp (-τ*(freeEnergy d m z/2))) := by
      simpa only [eq] using free_reference_gibbs hd hm (half_pos hτ)
    simpa only [eq] using thermal_trace_of_form comparisonBasis S.basis hτ B
      (fun z => freeEnergy d m z/2) S.energy sf qs qbound

end UV.ThermalPair.Smeared

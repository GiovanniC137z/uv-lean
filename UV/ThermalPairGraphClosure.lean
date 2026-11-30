import UV.ThermalPairRealization

/-! Weak operator identities can be extended by finite occupation cuts.
Continuity is taken in the parametrization of the exact free graph domain. -/
noncomputable section
namespace UV.ThermalPair.Smeared
open Real Set Filter
open scoped ComplexInnerProductSpace Topology

/-- Composing a photon-half-energy bounded operator with the free inverse
yields an ordinary bounded map on the full occupation Hilbert space. -/
theorem bounded_on_free_inverse {d m a C : ℝ} (ha : 0<a) (ha1 : 1≤a) (hC : 0≤C)
    (L : Interaction.domain d →ₗ[ℂ] MatterOccupation)
    (hL : ∀ ψ, ‖L ψ‖≤C*Interaction.graphSize d (ψ:MatterOccupation)) :
    ∃ A : MatterOccupation →L[ℂ] MatterOccupation, ‖A‖≤C/sqrt a ∧
      ∀ x, A x=L (freeResolventToPhotonDomain d m ha x) := by
  let D := physicalFreeResolvent d m ha
  let F := L.comp (freeResolventToPhotonDomain d m ha)
  have cap (x : MatterOccupation) : ‖F x‖ ≤ (C/sqrt a)*‖x‖ := by
    have eb := shifted_diagonal_form (physicalFreeEnergy d m) (physical_nonnegative d m) ha x
    have gcap : Interaction.graphSize d (D x)≤sqrt (a⁻¹*‖x‖^2) :=
      (photon_graph_weight_bound (d := d) (m := m) ha ha1 x).trans (sqrt_le_sqrt eb.2.2.2)
    calc
      _ ≤ C*Interaction.graphSize d (D x) := hL (freeResolventToPhotonDomain d m ha x)
      _ ≤ C*sqrt (a⁻¹*‖x‖^2) := mul_le_mul_of_nonneg_left gcap hC
      _ = _ := by rw [sqrt_mul (inv_nonneg.mpr ha.le),sqrt_inv,sqrt_sq (norm_nonneg _)]; ring
  let A := F.mkContinuous (C/sqrt a) cap
  exact ⟨A,LinearMap.mkContinuous_norm_le _ (div_nonneg hC (sqrt_nonneg _)) _,fun _ => rfl⟩

/-- Every occupation vector is the limit of the same finite coordinate cuts
used in the actual Hamiltonian graph. -/
theorem dense_finite_occupations :
    Dense {x : MatterOccupation | {i | x i≠0}.Finite} := by
  classical
  intro x
  let cut (s : Finset JointOccupation) := ∑ i ∈ s, lp.single 2 i (x i)
  have h : Tendsto cut atTop (𝓝 x) := lp.hasSum_single (by norm_num) x
  apply mem_closure_of_tendsto h
  apply Eventually.of_forall
  intro s
  apply s.finite_toSet.subset
  intro i hi
  by_contra hn
  apply hi
  simp only [cut,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  exact lp.single_apply_ne (E := fun _ : JointOccupation => ℂ) 2 j (x j)
    (fun e => hn (e ▸ hj))

/-- Once checked on finite occupations, a weak commutator written in
bounded graph coordinates holds on the whole operator domain. Here L and
R are the bounded graph-coordinate form of its two field rows. -/
theorem extend_weak_commutator
    (D H L₁ L₂ R : MatterOccupation →L[ℂ] MatterOccupation)
    (onFinite : ∀ (x y : MatterOccupation), {i | x i≠0}.Finite → {i | y i≠0}.Finite →
      ⟪H x,L₁ y⟫-⟪L₂ x,H y⟫=⟪D x,R y⟫) :
    ∀ x y : MatterOccupation, ⟪H x,L₁ y⟫-⟪L₂ x,H y⟫=⟪D x,R y⟫ := by
  have extend (x : MatterOccupation) (hx : {i | x i≠0}.Finite) : ∀ y : MatterOccupation,
      ⟪H x,L₁ y⟫-⟪L₂ x,H y⟫=⟪D x,R y⟫ :=
    fun y => dense_finite_occupations.induction
      (fun y hy => onFinite x y hx hy) (isClosed_eq (by fun_prop) (by fun_prop)) y
  intro x y
  exact dense_finite_occupations.induction
    (fun x hx => extend x hx y) (isClosed_eq (by fun_prop) (by fun_prop)) x

end UV.ThermalPair.Smeared

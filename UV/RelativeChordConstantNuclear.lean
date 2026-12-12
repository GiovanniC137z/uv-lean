import UV.RelativeChordConstantDeterminant
import UV.ThermalDuhamelTrace
import UV.WilsonChargeHSOperator

/-! A summable rank-one expansion of the full constant-connection
interaction in the Fourier-spin Hilbert space. -/
noncomputable section
namespace UV.RelativeSoft
open Set UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Matrix.Norms.L2Operator

/-- An actual nuclear operator on ℓ² has exactly the entries of the
relative Wilson interaction for a constant real connection, at all charges.
The series of rank-one trace costs converges without a momentum cutoff. -/
theorem relative_chord_constant_cell_nuclear {d m σ : ℝ} (hd : 0<d) (hs : 0<σ) (hm : 0<m)
    (e : ℝ) (a : OSFourSpace) :
    let b := modeBasis RelativeSpinMode
    ∃ T : Op (ℓ²(RelativeSpinMode,ℂ)), ∃ C : ℝ, NuclearCost RelativeSpinMode T C ∧
      ∀ l k,⟪b l,T (b k)⟫ = constantCellSpin hd σ e m a l k := by
  classical
  intro b
  let B := fun k => constantCellBlock hd σ e a k k * freeDiracPropagator m (boxMomentum d k)
  let v := fun k : RelativeSpinMode => ∑ i : Fin 4,B k.2 i k.1 • b (i,k.2)
  have bound k : ‖v k‖≤4*‖B k.2‖ := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ : Fin 4,‖B k.2‖ := Finset.sum_le_sum (fun i _ => by
        rw [norm_smul,b.orthonormal.norm_eq_one,mul_one]; exact wilson_matrix_entry_le_opnorm ..)
      _ = _ := by simp [nsmul_eq_mul]
  have sm := (relative_chord_cell_block_summable hd hs hm e a).mul_left 4
  have mass : Summable (fun k => ‖b k‖*‖v k‖) := by
    simp only [b.orthonormal.norm_eq_one,one_mul]
    apply (summable_prod_of_nonneg (fun k => norm_nonneg (v k))).mpr
    exact ⟨fun i => sm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => bound (i,k)),
      summable_of_finite_support (Set.toFinite _)⟩
  let R := fun k => (innerSL ℂ (b k)).smulRight (v k)
  have ops : Summable R := mass.of_norm_bounded fun k => by simp [R,ContinuousLinearMap.norm_smulRight_apply]
  refine ⟨∑' k,R k,∑' k,‖b k‖*‖v k‖,⟨b,v,mass,le_rfl,ops.hasSum⟩,?_⟩
  have action k : (∑' j,R j) (b k)=v k := by
    have H := (ContinuousLinearMap.apply ℂ (ℓ²(RelativeSpinMode,ℂ)) (b k)).hasSum ops.hasSum
    apply H.unique
    convert hasSum_ite_eq k (v k) using 1
    funext j
    change ⟪b j,b k⟫ • v j=_
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases hj : j=k <;> simp [hj]
  rintro ⟨i,l⟩ ⟨j,k⟩
  rw [action]
  dsimp only [v]
  simp_rw [inner_sum,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
  by_cases eqn : l=k
  · subst k; simp [B,constantCellSpin]
  · simp [eqn,constantCellSpin,relative_chord_constant_cell_symbol hd hs]

/-- An actual nuclear operator on ℓ² has exactly the entries of the
relative Wilson interaction for a constant real connection, at all charges.
The series of rank-one trace costs converges without a momentum cutoff. -/
theorem relative_chord_constant_nuclear {d m σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (hm : 0<m)
    (e : ℝ) (a : OSFourSpace) :
    let b := modeBasis RelativeSpinMode
    ∃ T : Op (ℓ²(RelativeSpinMode,ℂ)), ∃ C : ℝ, NuclearCost RelativeSpinMode T C ∧
      ∀ l k,⟪b l,T (b k)⟫ = relativeSpinMatrix (cube hd) hs e m (continuous_const (y:=a)) l k := by
  simpa only [relative_chord_constant_spin_agrees] using
    relative_chord_constant_cell_nuclear hd hs.1 hm e a

end UV.RelativeSoft

import UV.RelativeChordDeterminantLimit
import UV.RelativeChordLiftedColumn
import UV.ContinueNormalLatticePackets

/-! Removal of the ordinary cutoff for a constant connection on the fixed
sector-plane torus, including nonzero constant holonomy. -/
noncomputable section
namespace UV.RelativeSoft
open Filter Set MeasureTheory Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open scoped SchwartzMap Matrix.Norms.L2Operator Topology

private def reciprocalBasis {d : ℝ} (hd : 0<d) : NormalReciprocalBasis :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnitSMul (fun _ => hd.ne'.isUnit)

private def physicalMode {d : ℝ} (hd : 0<d) (k : TorusMode) : NormalReciprocalLattice (reciprocalBasis hd) :=
  ∑ i, k i • (⟨reciprocalBasis hd i,Submodule.subset_span ⟨i,rfl⟩⟩ : NormalReciprocalLattice (reciprocalBasis hd))

private theorem physicalMode_coe {d : ℝ} (hd : 0<d) (k : TorusMode) :
    (physicalMode hd k : OSFourSpace)=boxMomentum d k := by
  change (↑(∑ i,k i • (⟨_,_⟩ : NormalReciprocalLattice (reciprocalBasis hd))) : OSFourSpace)=_
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,←Int.cast_smul_eq_zsmul ℝ,reciprocalBasis,
    Module.Basis.isUnitSMul_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  ext j
  change (EuclideanSpace.proj j : OSFourSpace →L[ℝ] ℝ) (∑ i,(k i : ℝ) • d • EuclideanSpace.single i 1)=_
  rw [map_sum]
  simp [boxMomentum,ChargedDirichlet.modeVector,EuclideanSpace.single_apply,mul_comm]

private theorem physicalMode_injective {d : ℝ} (hd : 0<d) : Function.Injective (physicalMode hd) := by
  intro k l h
  have eqn := congrArg (fun w : NormalReciprocalLattice (reciprocalBasis hd) => (w:OSFourSpace)) h
  simp only [physicalMode_coe,boxMomentum] at eqn
  have ve := smul_right_injective _ hd.ne' eqn
  funext i
  have hi : (k i : ℝ)=(l i : ℝ) := congrArg (fun x : OSFourSpace => x i) ve
  exact_mod_cast hi

/-- The shifted heat kinetic symbol restricted to actual Fourier modes is
absolutely summable at every positive width up to one. The shift may be
any real sector-plane vector. -/
theorem relative_chord_shifted_kinetic_summable {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (s : OSFourSpace) :
    Summable (fun k => ‖kinetic σ (boxMomentum d k+s)‖) := by
  let b := reciprocalBasis hd
  let f := fun x : OSFourSpace => normalPacketWeight (σ • (x+s))
  have mf : Measurable f := by unfold f normalPacketWeight; fun_prop
  obtain ⟨_,_,H⟩ := normal_lattice_scaled_packet_shifts b
  have hi := (integrable_map_measure mf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp (H σ hs.1 hs.2 s).1
  have sum := (integrable_count_iff.mp hi).comp_injective (physicalMode_injective hd)
  let C : ℝ := 2^6*(Finset.Iic (6,0)).sup (fun t : ℕ×ℕ => SchwartzMap.seminorm ℝ t.1 t.2) unitKinetic
  have decay x : ‖unitKinetic x‖ ≤ C * normalPacketWeight x := by
    rw [normalPacketWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    simpa only [C,mul_comm ‖unitKinetic x‖,norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(6,0)) (le_refl 6) (le_refl 0) unitKinetic x
  apply (sum.mul_left (σ⁻¹*C)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  change ‖kinetic σ (boxMomentum d k+s)‖ ≤ σ⁻¹*C*‖f (physicalMode hd k)‖
  rw [physicalMode_coe,kinetic_scaled hs.1,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs.1).le,mul_assoc]
  have pos : 0≤f (boxMomentum d k) := by dsimp [f,normalPacketWeight]; positivity
  rw [Real.norm_of_nonneg pos]
  exact mul_le_mul_of_nonneg_left (decay _) (inv_pos.mpr hs.1).le

/-- The operator norms of the four-spin blocks of the actual constant
relative interaction are summable over the momentum lattice. -/
theorem relative_chord_constant_block_summable {d m σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (hm : 0<m)
    (e : ℝ) (a : OSFourSpace) :
    Summable (fun k => ‖relativeFourierBlock hd hs e (continuous_const (y:=a)) k k *
      freeDiracPropagator m (boxMomentum d k)‖) := by
  have h0 := relative_chord_shifted_kinetic_summable hd hs 0
  simp only [add_zero] at h0
  have h1 := relative_chord_shifted_kinetic_summable hd hs (e • a)
  apply ((h1.add h0).mul_right m⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  let q := boxMomentum d k
  have resolvent : ‖freeDiracPropagator m q‖≤m⁻¹ := by
    rw [wilson_free_propagator_norm hm]
    apply inv_anti₀ hm
    exact (Real.le_sqrt hm.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  simp only [relative_chord_constant_block,if_true]
  exact (norm_mul_le ..).trans (mul_le_mul (norm_sub_le ..) resolvent (norm_nonneg _) (by positivity))

/-- A constant connection requires no additional trace-summability
hypothesis. The unweighted ordinary determinant limit and its upper
bound hold for every real charge and constant field. -/
theorem relative_chord_constant_ordinary_limit {d m : ℝ} (hd : 0<d) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ (e : ℝ) (a : OSFourSpace),
      let X := relativeSpinMatrix hd hs e m (continuous_const (y:=a))
      ∃ z : ℂ, Tendsto (fun S : Finset TorusMode => (1+spinCut X S).det) atTop (𝓝 z) ∧
        ‖z‖≤exp (C/σ^4) := by
  obtain ⟨C,hC,H⟩ := relative_chord_ordinary_limit hd hm
  refine ⟨C,hC,?_⟩
  intro σ hs e a X
  apply H σ hs e (continuous_const (y:=a))
  apply summable_sum
  intro i _
  exact (relative_chord_constant_block_summable hd hs hm e a).of_norm_bounded
    (fun k => wilson_matrix_entry_le_opnorm _ i i)

end UV.RelativeSoft

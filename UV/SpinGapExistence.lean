import UV.SpinGapSpectral
import UV.SpinGapDirac

/-! Existence in the unshifted Pauli convention.
The apparent scalar shift in the projection is subtracted from the
spectral rates. The sign of the resulting generator is proved from
the first-order square on the core, passed through graph closure. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open UV.FurtherBoundaryCollar (spinMultiplier)
open scoped InnerProductSpace

def pauliPotential (ν β m : ℝ) (s : Fin 2)
    (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 < shiftedPotential ν β m s r) : Potential :=
  ⟨_, shiftedPotential_smooth ν β m s,hp⟩

theorem pauli_core_lower (ν β m : ℝ) (s : Fin 2)
    (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 < shiftedPotential ν β m s r) (u : radialTests) :
    let z := (pauliPotential ν β m s hp).lift u
    (1+m)*‖z.fst‖^2 ≤ ‖z‖^2 := by
  intro z
  let p := pauliPotential ν β m s hp
  have h₀ : regularRadial (fun _ => 0) continuous_const = 0 := by
    apply Lp.ext
    filter_upwards [regularRadial_coe (fun _ => 0) continuous_const,Lp.coeFn_zero ℝ 2 radialMeasure]
      with r h₁ h₂
    exact h₁.trans h₂.symm
  have hE : ‖z‖^2 = pauliAction ν β m s 1 (fun _ => 0) u := by
    rw [pauliAction_eq _ _ _ _ _ _ continuous_const]
    change ‖z‖^2 = action p.V 1 (fun _ => 0) u
    rw [←p.objective_lift _ _ continuous_const,Potential.objective,h₀,sub_zero,one_mul,
      WithLp.prod_norm_sq_eq_of_L2]
  have hu := u.property.1.continuous
  have hw := (cutoff_mul_smooth u.property.1 u.property.2 (spinMultiplier_smooth ν β)).continuous
  have hW : Continuous (fun r => chirality s * spinMultiplier ν β r * u.val r) := by
    convert (continuous_const (y:=chirality s)).mul hw using 1
    funext r; ring
  have hd := u.property.1.continuous_deriv (by simp)
  have hi : Integrable (fun r => (u.val r-0)^2 +
      1*((deriv u.val r-chirality s * spinMultiplier ν β r * u.val r)^2 + m*u.val r^2))
      radialMeasure := by
    exact (((hu.sub continuous_const).pow 2).add (continuous_const.mul
      (((hd.sub hW).pow 2).add (continuous_const.mul (hu.pow 2))))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hi' : Integrable (fun r => (1+m)*u.val r^2) radialMeasure :=
    (continuous_const.mul (hu.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hE]
  change (1+m)*‖radialTestEmbedding u‖^2 ≤ _
  rw [Potential.real_norm _ _ (radialTestEmbedding_coe u),←integral_const_mul]
  apply integral_mono hi' hi
  intro r
  linarith [sq_nonneg (deriv u.val r-chirality s * spinMultiplier ν β r * u.val r)]

theorem pauli_rate_nonnegative {ν β m : ℝ} {s : Fin 2}
    (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 < shiftedPotential ν β m s r)
    (f : RealRadialL2) (hf : ‖f‖ = 1) {e : ℝ} (he : 0 < e)
    (heq : (pauliPotential ν β m s hp).resolvent f = e • f) :
    0 ≤ (e⁻¹-1)-m := by
  let p := pauliPotential ν β m s hp
  obtain ⟨u,hu⟩ := p.approx (p.proj_mem f)
  have h₁ : Tendsto (fun n => (p.lift (u n)).fst) atTop (𝓝 (p.proj f).fst) :=
    Potential.first.continuous.continuousAt.tendsto.comp hu
  have h := le_of_tendsto_of_tendsto ((h₁.norm.pow 2).const_mul (1+m)) (hu.norm.pow 2)
    (Eventually.of_forall fun n => pauli_core_lower ν β m s hp (u n))
  change p.resolvent f = _ at heq
  change (1+m)*‖p.resolvent f‖^2 ≤ ‖p.proj f‖^2 at h
  rw [p.proj_norm_sq,heq,norm_smul,Real.norm_of_nonneg he.le,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hf] at h
  have h' : (1+m)*e ≤ 1 := by
    apply le_of_mul_le_mul_right _ he
    linarith
  field_simp
  linarith

def NonnegativeSpectralHeat (H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i), H = spectralHeat b r hr

theorem pauli_heat_exists {ν β m : ℝ} {s : Fin 2}
    (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 < shiftedPotential ν β m s r) :
    ∃ H, PauliHeat ν β m s H ∧ NonnegativeSpectralHeat H := by
  let p := pauliPotential ν β m s hp
  obtain ⟨ι,b,e,he,h⟩ := p.resolvent_basis
  let r := fun i => (e i)⁻¹-1
  have hr (i) : 0 ≤ r i := sub_nonneg.mpr ((one_le_inv₀ (h i).1).mpr (h i).2)
  let q := fun i => r i-m
  have hq (i) : 0 ≤ q i :=
    pauli_rate_nonnegative hp (b i) (b.orthonormal.norm_eq_one i) (h i).1 (he i)
  obtain ⟨R,hR,hlim⟩ := p.spectral_friedrichs b e he (fun i => (h i).1) hr
  refine ⟨spectralHeat b q hq,⟨R,?_,?_⟩,⟨ι,b,q,hq,rfl⟩⟩
  · intro t ht f hf
    simp only [pauliAction_eq ν β m s t f hf]
    exact hR t ht f hf
  · intro t ht f
    have hs : exp (-(m*t)) • spectralHeat b q hq t f = spectralHeat b r hr t f := by
      apply b.repr.injective
      apply lp.ext
      funext i
      change b.repr (_ • _) i = b.repr _ i
      rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,spectralHeat_repr,
        spectralHeat_repr,heatCoefficient_of_nonneg _ ht.le,heatCoefficient_of_nonneg _ ht.le]
      simp only [RCLike.ofReal_real_eq_id, id_eq,←mul_assoc,←exp_add]
      unfold q
      ring_nf
    rw [hs]
    exact hlim t ht f

end UV.SpinGap

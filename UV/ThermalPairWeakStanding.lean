import UV.ThermalPairWeakCanonical

/-! Normalized standing-mode equations in weak form. The inner products
involve one application of each unbounded operator to each vector. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real
open scoped ComplexInnerProductSpace ComplexConjugate

/-- Combining the two adjoint ladder identities cancels the magnetic
current in the velocity and gives its physical coefficient in the force. -/
theorem standing_weak_equations {d : ℝ} (hd : 0<d) (j : MaxwellMode) (r g : ℝ)
    (J : EndOp) (x y : domain d) (Hx Hy : MatterOccupation)
    (ann : ⟪Hx,annihilationMap hd j y⟫-⟪creationMap hd j x,Hy⟫ =
      -(photonFrequency d j:ℂ)*⟪x.val,annihilationMap hd j y⟫-
      ((g/sqrt 2*exp (-r*photonFrequency d j)*sqrt (photonFrequency d j):ℝ):ℂ)*⟪x.val,J y.val⟫)
    (cre : ⟪Hx,creationMap hd j y⟫-⟪annihilationMap hd j x,Hy⟫ =
      (photonFrequency d j:ℂ)*⟪x.val,creationMap hd j y⟫+
      ((g/sqrt 2*exp (-r*photonFrequency d j)*sqrt (photonFrequency d j):ℝ):ℂ)*⟪x.val,J y.val⟫) :
    ⟪Hx,formPosition hd j y⟫-⟪formPosition hd j x,Hy⟫ =
      -Complex.I*⟪x.val,formMomentum hd j y⟫ ∧
    ⟪Hx,formMomentum hd j y⟫-⟪formMomentum hd j x,Hy⟫ =
      Complex.I*((photonFrequency d j:ℂ)^2*⟪x.val,formPosition hd j y⟫+
        ((g*photonFrequency d j*exp (-r*photonFrequency d j):ℝ):ℂ)*⟪x.val,J y.val⟫) := by
  let k := photonFrequency d j
  let t := sqrt (2*k)
  let γ := g/sqrt 2*exp (-r*k)*sqrt k
  let c := g*k*exp (-r*k)
  have hk : 0<k := photonFrequency_pos hd j
  have htwo := Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)
  have coef : 2*k*γ=t*c := by
    dsimp only [γ,t,c]
    rw [sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp [show sqrt 2≠0 by positivity]
    linear_combination -g*htwo
  have hc : 2*(k:ℂ)*(γ:ℂ)*(t:ℂ)⁻¹=(c:ℂ) := by
    have ht : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by positivity)).ne'
    field_simp [ht]
    exact_mod_cast coef
  change _ = -(k:ℂ)*_-(γ:ℂ)*_ at ann
  change _ = (k:ℂ)*_+(γ:ℂ)*_ at cre
  simp only [formPosition,formMomentum,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    map_mul,map_inv₀,Complex.conj_I,Complex.conj_ofReal]
  simp only [←show k=photonFrequency d j from rfl,←show t=sqrt (2*k) from rfl,
    ←show c=g*k*exp (-r*k) from rfl]
  constructor
  · linear_combination ((t:ℂ)⁻¹)*(cre+ann) +
      ((k:ℂ)*(t:ℂ)⁻¹*(⟪x.val,creationMap hd j y⟫-⟪x.val,annihilationMap hd j y⟫))*Complex.I_sq
  · linear_combination (Complex.I*(k:ℂ)*(t:ℂ)⁻¹)*(cre-ann) + (Complex.I*⟪x.val,J y.val⟫)*hc

/-- The absolute photon form energy of a single standing mode, including
its zero-point contribution. -/
theorem form_quadrature_energy {d : ℝ} (hd : 0<d) (j : MaxwellMode) (x : domain d) :
    (photonFrequency d j)^2*‖formPosition hd j x‖^2+‖formMomentum hd j x‖^2 =
      2*photonFrequency d j*‖annihilationMap hd j x‖^2+photonFrequency d j*‖x.val‖^2 := by
  let k := photonFrequency d j
  let C := creationMap hd j x
  let A := annihilationMap hd j x
  have hk : 0<k := photonFrequency_pos hd j
  have hn : sqrt (2*k)≠0 := (sqrt_pos.mpr (by positivity)).ne'
  have sq := sq_sqrt (show 0≤2*k by positivity)
  have cn : ‖C‖^2=‖A‖^2+‖x.val‖^2 := creation_square hd x.val x.property j
  have par := parallelogram_law_with_norm ℂ C A
  simp only [formPosition,formMomentum,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    norm_smul,norm_mul,norm_inv,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (photonFrequency_pos hd j).le]
  change k^2*((sqrt (2*k))⁻¹*‖C+A‖)^2+(k*(sqrt (2*k))⁻¹*‖C-A‖)^2=_
  change _=2*k*‖A‖^2+k*‖x.val‖^2
  field_simp [hn]
  rw [mul_comm k 2,sq]
  linear_combination k*par + 2*k*cn

/-- A mode's quadratic oscillator energy is bounded by the full photon
energy and its explicit vacuum contribution. -/
theorem form_quadrature_energy_le {d : ℝ} (hd : 0<d) (j : MaxwellMode) (x : domain d) :
    (photonFrequency d j)^2*‖formPosition hd j x‖^2+‖formMomentum hd j x‖^2 ≤
      2*(∑' z, photonEnergy d z*‖x.val z‖^2)+photonFrequency d j*‖x.val‖^2 := by
  rw [form_quadrature_energy]
  have bound := le_hasSum (photon_rows_energy hd x.property) j
    (fun i _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  change photonFrequency d j*‖annihilationMap hd j x‖^2 ≤ _ at bound
  linarith only [bound]

end UV.ThermalPair.Smeared.Interaction

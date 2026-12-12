import UV.SpinDepthModel

/-! Exact squared dispersion and the dilation estimate for the derivatives
of the same finite-slot symbol. All translations will be allowed. -/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator SchwartzMap

namespace UV.SectorPlane

theorem spin_dispersion (S : SpinClifford) (v : ℝ) {κ r : ℝ} (hκ : 0<κ) (hr : 0<r)
    (m : ℝ) (k : Spatial) :
    let H := ((spinHopping S v hκ hr).data k).hamiltonian m
    H * H = (m^2+v^2*‖k‖^2*exp (-2*κ*r*‖k‖^2)) • (1:DiracMatrix) := by
  intro H
  unfold H
  rw [GradedHopping.hamiltonian_square]
  change ((m^2:ℝ):ℂ) • (1:DiracMatrix) + spinSymbol S v hκ hr k * spinSymbol S v hκ hr k=_
  rw [spin_symbol_apply,Matrix.smul_mul,Matrix.mul_smul,S.slash_square,smul_smul,smul_smul,add_smul]
  congr 1
  congr 1
  rw [show -2*κ*r*‖k‖^2=-(κ*r*‖k‖^2)+ -(κ*r*‖k‖^2) by ring,exp_add]
  ring

theorem spin_scale (S : SpinClifford) (v : ℝ) {κ r : ℝ} (hκ : 0<κ) (hr : 0<r)
    (k : Spatial) :
    spinSymbol S v hκ hr k = (sqrt r)⁻¹ • spinSymbol S v hκ zero_lt_one (sqrt r • k) := by
  rw [spin_symbol_apply,spin_symbol_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow,sq_sqrt hr.le,map_smul,mul_one,←mul_assoc]
  rw [smul_comm (sqrt r)⁻¹,inv_smul_smul₀ (sqrt_pos.mpr hr).ne']

/-- The width dilation contracts the derivative directions. The factor
outside the derivative is the cost of a single power of momentum. -/
theorem spin_scale_derivative (S : SpinClifford) (v : ℝ) {κ r : ℝ} (hκ : 0<κ) (hr : 0<r)
    (hr1 : r≤1) (d : ℕ) (x : Spatial) :
    ‖iteratedFDeriv ℝ d (spinSymbol S v hκ hr) x‖ ≤
      (sqrt r)⁻¹*‖iteratedFDeriv ℝ d (spinSymbol S v hκ zero_lt_one) (sqrt r • x)‖ := by
  let F := spinSymbol S v hκ zero_lt_one
  let T := sqrt r • ContinuousLinearMap.id ℝ Spatial
  let U := (sqrt r)⁻¹ • ContinuousLinearMap.id ℝ DiracMatrix
  have eq : ⇑(spinSymbol S v hκ hr)=U ∘ (F ∘ T) := funext (spin_scale S v hκ hr)
  have smooth := F.smooth (n := (d:ℕ∞))
  have tnorm : ‖T‖≤1 := by
    unfold T
    rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,
      Real.norm_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_one.mpr hr1
  have unorm : ‖U‖ ≤ (sqrt r)⁻¹ := by
    apply U.opNorm_le_bound (by positivity)
    intro z
    change ‖(((sqrt r)⁻¹:ℝ):ℂ) • z‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [eq,U.iteratedFDeriv_comp_left (smooth.comp T.contDiff).contDiffAt le_rfl,
    T.iteratedFDeriv_comp_right smooth x le_rfl]
  apply (U.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_mul_of_nonneg_right unorm (norm_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => tnorm)

/-- A translated lattice can be summed using the fixed power five.
The single finite inverse-depth cost is independent of derivative directions. -/
theorem spin_decay (S : SpinClifford) (v : ℝ) {κ : ℝ} (hκ : 0<κ) (d : ℕ) :
    ∃ K : ℝ, 0≤K ∧ ∀ r : ℝ, ∀ hr : 0<r, r≤1 → ∀ x : Spatial,
      (1+‖x‖)^5*‖iteratedFDeriv ℝ d (spinSymbol S v hκ hr) x‖ ≤ K*r⁻¹^6 := by
  let F := spinSymbol S v hκ zero_lt_one
  let K : ℝ := 2^5*(Finset.Iic (5,d)).sup (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) F
  have bound (x : Spatial) : (1+‖x‖)^5*‖iteratedFDeriv ℝ d F x‖ ≤ K :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5,d)) (le_refl 5) (le_refl d) F x
  have hK : 0 ≤ K := (mul_nonneg (by positivity) (norm_nonneg _)).trans (bound 0)
  refine ⟨K,hK,?_⟩
  intro r hr hr1 x
  have hs := sqrt_pos.mpr hr
  have hs1 := sqrt_le_one.mpr hr1
  have hsr : r ≤ sqrt r := (le_sqrt hr.le hr.le).mpr (pow_le_of_le_one hr.le hr1 (by decide))
  have cmp : 1+‖x‖ ≤ (sqrt r)⁻¹*(1+‖sqrt r • x‖) := by
    rw [←div_eq_inv_mul,le_div_iff₀ hs,norm_smul,Real.norm_of_nonneg hs.le]
    linarith only [hs1]
  let N := ‖iteratedFDeriv ℝ d F (sqrt r • x)‖
  have hN : 0≤N := norm_nonneg _
  calc
    _ ≤ ((sqrt r)⁻¹*(1+‖sqrt r • x‖))^5*((sqrt r)⁻¹*N) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) cmp 5)
        (spin_scale_derivative S v hκ hr hr1 d x) (norm_nonneg _) (by positivity)
    _ = ((1+‖sqrt r • x‖)^5*N)*((sqrt r)⁻¹)^6 := by ring
    _ ≤ K*r⁻¹^6 := mul_le_mul (bound _) (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hsr) 6)
      (by positivity) hK

end UV.SectorPlane

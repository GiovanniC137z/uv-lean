import UV.SwitchedReturnHeat

/-! Estimates away from the contractible short return on the angular-switched chart. -/
noncomputable section
namespace UV.ClosedReturn
open Set Real MeasureTheory UV.SectorPlane

/-- On every radial history in (0,1], half of the angular action with
nonzero integer character absorbs each fixed power of the Coulomb occupation.
The surviving half is available for the small-depth transition estimate. -/
theorem angular_absorbs_coulomb {ℓ : ℤ} (hl : ℓ≠0) {B T : ℝ} (hB : 0≤B) (hT : 0≤T) (n : ℕ) :
    ∃ K>0, ∀ (X C : ℝ→ℝ), ∀ {s t : ℝ}, s≤t → t-s≤T →
    let μ := volume.restrict (Ioc s t)
    (∀ᵐ q ∂μ, X q∈Ioc (0:ℝ) 1 ∧ 0≤C q ∧ C q≤B*(1+(X q)⁻¹)) →
    Integrable C μ → Integrable (fun q => (X q)⁻¹^8) μ →
    (∫ q,C q ∂μ)^n*exp (-((ℓ:ℝ)^2)*(∫ q,(X q)⁻¹^8 ∂μ)) ≤
      K*exp (-((ℓ:ℝ)^2/2)*(∫ q,(X q)⁻¹^8 ∂μ)) := by
  let a := (ℓ:ℝ)^2/2
  have pos : 0<a := half_pos (sq_pos_of_ne_zero (by exact_mod_cast hl))
  let K := B^n*exp (a*T)*(n.factorial:ℝ)/a^n
  have nnK : 0≤K := by dsimp [K]; positivity
  refine ⟨1+K,by positivity,?_⟩
  intro X C s t order slab μ ok ic ix
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let A := ∫ q,(X q)⁻¹^8 ∂μ
  have nn : 0≤A := integral_nonneg fun q => by positivity
  have vac : 0≤∫ q,C q ∂μ := integral_nonneg_of_ae (ok.mono fun _ h => h.2.1)
  have cost := integral_mono_ae ic (((integrable_const (1:ℝ)).add ix).const_mul B) (ok.mono fun q h => by
    apply h.2.2.trans; apply mul_le_mul_of_nonneg_left _ hB
    change 1+(X q)⁻¹ ≤ 1+(X q)⁻¹^8
    have hi : 1≤(X q)⁻¹ := (one_le_inv₀ h.1.1).mpr h.1.2
    linarith only [le_self_pow₀ hi (by decide : (8:ℕ)≠0)])
  have m : μ.real univ=t-s := by simp [μ,measureReal_def,ENNReal.toReal_ofReal (sub_nonneg.mpr order)]
  simp only [Pi.add_apply] at cost
  rw [integral_const_mul,integral_add (integrable_const _) ix,integral_const,smul_eq_mul,m,mul_one] at cost
  have total : (∫ q,C q ∂μ)^n ≤ (B*(T+A))^n := pow_le_pow_left₀ vac (cost.trans (by gcongr)) n
  have fac := pow_div_factorial_le_exp (a*(T+A)) (by positivity) n
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n.factorial),mul_pow] at fac
  have mass : (T+A)^n ≤ exp (a*(T+A))*(n.factorial:ℝ)/a^n := by
    rw [le_div_iff₀ (pow_pos pos n)]; linarith only [fac]
  rw [mul_pow] at total
  have sum := calc
    (∫ q,C q ∂μ)^n ≤ B^n*((T+A)^n) := total
    _ ≤ B^n*(exp (a*(T+A))*(n.factorial:ℝ)/a^n) := mul_le_mul_of_nonneg_left mass (pow_nonneg hB n)
  have ex : exp (a*(T+A))*exp (-((ℓ:ℝ)^2)*A) = exp (a*T)*exp (-a*A) := by
    rw [←exp_add,←exp_add]; congr 1; dsimp [a]; ring
  change _*exp (-((ℓ:ℝ)^2)*A) ≤ (1+K)*exp (-a*A)
  calc
    _ ≤ (B^n*(exp (a*(T+A))*(n.factorial:ℝ)/a^n))*exp (-((ℓ:ℝ)^2)*A) :=
      mul_le_mul_of_nonneg_right sum (exp_pos _).le
    _ = K*exp (-a*A) := by
      dsimp only [K]
      linear_combination (B^n*(n.factorial:ℝ)/a^n)*ex
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-- Reserving half of each Gaussian leaves exponential suppression for a
nonzero total period of length at least L, uniformly in both endpoints. -/
theorem winding_reserve {κ b r u L : ℝ} (hk : 0<κ) (hr : 0<r) (hu : 0<u)
    (rb : r≤2*b) (ub : u≤2*b) (hL : 0≤L) (z w : Spatial) (period : L≤‖z+w‖) :
    exp (-(‖z‖^2/(4*κ*r)+‖w‖^2/(4*κ*u))) ≤
      exp (-(L^2/(32*κ*b)))*exp (-(‖z‖^2/(8*κ*r)+‖w‖^2/(8*κ*u))) := by
  have hb : 0<b := by linarith
  have L2 := pow_le_pow_left₀ hL (period.trans (norm_add_le z w)) 2
  have geom : L^2 ≤ 2*(‖z‖^2+‖w‖^2) := by nlinarith only [L2,sq_nonneg (‖z‖-‖w‖)]
  have rd : 8*κ*r≤16*κ*b := by nlinarith [mul_le_mul_of_nonneg_left rb hk.le]
  have ud : 8*κ*u≤16*κ*b := by nlinarith [mul_le_mul_of_nonneg_left ub hk.le]
  have lz := div_le_div_of_nonneg_left (sq_nonneg ‖z‖) (by positivity : 0<8*κ*r) rd
  have lw := div_le_div_of_nonneg_left (sq_nonneg ‖w‖) (by positivity : 0<8*κ*u) ud
  have lg := div_le_div_of_nonneg_right geom (show 0≤32*κ*b by positivity)
  rw [←exp_add,exp_le_exp]
  have a : ‖z‖^2/(4*κ*r)=2*(‖z‖^2/(8*κ*r)) := by ring
  have c : ‖w‖^2/(4*κ*u)=2*(‖w‖^2/(8*κ*u)) := by ring
  have e : 2*(‖z‖^2+‖w‖^2)/(32*κ*b) = ‖z‖^2/(16*κ*b)+‖w‖^2/(16*κ*b) := by ring
  rw [e] at lg
  rw [a,c]; linarith only [lg,lz,lw]

/-- For a short dwell and well-separated radii, the free one-dimensional
Dirichlet majorant itself supplies exponential decay in inverse depth cubed. -/
theorem separated_depth_gaussian {b τ r u : ℝ} (hb : 0<b) (ht : 0<τ)
    (short : τ≤b^5) (gap : b≤|r-u|) :
    exp (-((r-u)^2/(4*τ))) ≤ exp (-(1/(4*b^3))) := by
  rw [exp_le_exp,neg_le_neg_iff]
  have sq := pow_le_pow_left₀ hb.le gap 2
  rw [sq_abs] at sq
  have bound := div_le_div_of_nonneg_left (sq_nonneg b) (show 0<4*τ by positivity)
    (mul_le_mul_of_nonneg_left short (by norm_num : (0:ℝ)≤4))
  calc
    _ = b^2/(4*b^5) := by field_simp
    _ ≤ _ := bound.trans (div_le_div_of_nonneg_right sq (by positivity))

/-- A trajectory staying below twice its initial scale for the first b⁵/2
time units pays a definite angular action, even as the initial depth vanishes. -/
theorem confined_angular_decay {ℓ : ℤ} (hl : ℓ≠0) {b : ℝ} (hb : 0<b)
    (s : ℝ) (X : ℝ→ℝ) :
    let μ := volume.restrict (Ioc s (s+b^5/2))
    (∀ᵐ q ∂μ, 0<X q ∧ X q≤2*b) → Integrable (fun q => (X q)⁻¹^8) μ →
    exp (-((ℓ:ℝ)^2/2)*(∫ q,(X q)⁻¹^8 ∂μ)) ≤ exp (-(1/(1024*b^3))) := by
  intro μ band intX
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have le := integral_mono_ae (integrable_const ((2*b)⁻¹^8)) intX (band.mono fun q h =>
    pow_le_pow_left₀ (by positivity) (inv_anti₀ h.1 h.2) 8)
  have mass : μ.real univ=b^5/2 := by
    simp [μ,measureReal_def,ENNReal.toReal_ofReal (show 0≤b^5/2 by positivity)]
  rw [integral_const,smul_eq_mul,mass] at le
  have hu : 1≤(ℓ:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ)≤ℓ^2 by have := sq_pos_of_ne_zero hl; omega)
  have h := mul_le_mul (show (1:ℝ)/2≤(ℓ:ℝ)^2/2 by linarith) le (by positivity) (by positivity)
  rw [exp_le_exp,neg_mul,neg_le_neg_iff]
  apply le_trans _ h
  apply le_of_eq; field_simp; norm_num

end UV.ClosedReturn

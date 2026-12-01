import UV.ChargedRadialBasis

/-! Uniform mode-by-mode Agmon envelope for the charged radial heat series.
The matching radius varies with the actual eigenvalue. -/
noncomputable section
open MeasureTheory Real Set
open UV.CollarEigenmode UV.ChargedBridge UV.ContinueCollarHSIdentity
open scoped RealInnerProductSpace
namespace UV.MovingChargedDepth

/-- The Hilbert-space Green row estimate upgrades to a pointwise bound on
every normalized classical representative, all the way to the outer edge. -/
theorem charged_mode_uniform (J : AngularCharge) (b : ChargedBasis J) (i : b.index) :
    ∀ r ∈ Ioc 0 1, |b.u i r| ≤ b.energy i * (6*angularScale J)⁻¹ := by
  let E := b.energy i
  let hc := angularScale_pos J
  have pos : 0 < E := (by positivity : 0 < 2+((J:ℤ):ℝ)^2).trans (b.classicalMode i).energy_floor
  have hcap : ∀ᵐ r ∂radialMeasure, |b.u i r| ≤ E*(6*angularScale J)⁻¹ := by
    have he := greenOperator_coe hc (b.basis i)
    rw [b.eigen i] at he
    filter_upwards [he, Lp.coeFn_smul (b.energy i)⁻¹ (b.basis i), b.represents i] with r hh hs hr
    rw [hs,Pi.smul_apply,smul_eq_mul,hr,←greenRow_pair hc r (b.basis i)] at hh
    have hi := norm_inner_le_norm (𝕜 := ℝ) (greenRow hc r) (b.basis i)
    rw [←hh,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr pos),b.basis.orthonormal.norm_eq_one,mul_one] at hi
    have hb := hi.trans (greenRow_mass_bound hc r)
    change E⁻¹*|b.u i r| ≤ _ at hb
    simpa [←mul_assoc,pos.ne'] using mul_le_mul_of_nonneg_left hb pos.le
  have hcont := (b.classicalMode i).cont.abs.mono Ioc_subset_Icc_self
  have heq := Measure.eqOn_Ioc_of_ae_eq volume (hcap.mono fun r h => min_eq_left h)
    (hcont.inf continuousOn_const) hcont
  intro r hr
  exact min_eq_left_iff.mp (heq hr)

/-- The charged sector j admits a common explicit envelope at any strict
Agmon rate c<|j|/3. Its eigenvalue correction grows as exp(C E^(3/8)). -/
theorem charged_mode_agmon (J : AngularCharge) (b : ChargedBasis J) {c : ℝ}
    (hc : 0<c) (hgap : (3*c)^2 < ((J:ℤ):ℝ)^2) (i : b.index) (r : ℝ) (hr : r ∈ Ioc 0 1) :
    let E := b.energy i
    let D := ((J:ℤ):ℝ)^2 - (3*c)^2
    |b.u i r| ≤ (E*(6*angularScale J)⁻¹)*exp (c*(E/D)^(3/8 : ℝ)-c/r^3) := by
  intro E D
  have hD : 0<D := sub_pos.mpr hgap
  have hDE : D ≤ E := by
    have := (b.classicalMode i).energy_floor
    dsimp [E,D]
    linarith [sq_nonneg (3*c)]
  have hE := hD.trans_le hDE
  let h := (D/E)^(1/8 : ℝ)
  have hp : 0<h := Real.rpow_pos_of_pos (div_pos hD hE) _
  have h1 : h ≤ 1 := Real.rpow_le_one (div_nonneg hD.le hE.le) ((div_le_one hE).mpr hDE) (by norm_num)
  have eighth : h^8 = D/E := by
    change ((D/E)^(1/8 : ℝ))^8 = _
    rw [←Real.rpow_mul_natCast (div_nonneg hD.le hE.le)]
    norm_num
  have invthird : 1/h^3 = (E/D)^(3/8 : ℝ) := by
    rw [show E/D=(D/E)⁻¹ by rw [inv_div],Real.inv_rpow (div_nonneg hD.le hE.le)]
    change 1/((D/E)^(1/8 : ℝ))^3 = _
    rw [←Real.rpow_mul_natCast (div_nonneg hD.le hE.le)]
    norm_num
  have envelope := charged_mode_uniform J b i
  let A := E*(6*angularScale J)⁻¹
  have hA : 0≤A := mul_nonneg hE.le (inv_nonneg.mpr (mul_nonneg (by norm_num) (angularScale_pos J).le))
  have exponent : c*(E/D)^(3/8 : ℝ)=c/h^3 := by rw [←invthird]; ring
  rw [exponent]
  by_cases hsmall : r ≤ h
  · have H := b.classicalMode i
    have hb := dirichlet_mode_bound hc hp hE.le (H.cont.mono (Icc_subset_Icc_right h1)) H.zero
      (fun x hx => H.first x ⟨hx.1,hx.2.trans_le h1⟩) (fun x hx => H.second x ⟨hx.1,hx.2.trans_le h1⟩)
      (show E*h^8 ≤ D by rw [eighth]; field_simp; rfl) r ⟨hr.1.le,hsmall⟩
    have hhcap := envelope h ⟨hp,h1⟩
    have hrh := pow_le_pow_left₀ hr.1.le hsmall 2
    have factor : (|b.u i h|/barrier c h)*barrier c r =
        (|b.u i h| *(r^2/h^2))*exp (c/h^3-c/r^3) := by
      simp only [barrier,Real.exp_sub,neg_div,Real.exp_neg]
      field_simp
    apply hb.trans
    rw [factor]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (sq_pos_of_pos hp)).mpr hrh)).trans hhcap
  · apply (envelope r hr).trans
    apply le_mul_of_one_le_right hA
    apply Real.one_le_exp_iff.mpr
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left hc.le (pow_pos hp _) (pow_le_pow_left₀ hp.le (le_of_not_ge hsmall) _))

private theorem damped_energy_cost {T : ℝ} (hT : 0<T) (B : ℝ) (hB : 0≤B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℝ, 1 ≤ E →
      E^2 * exp (-T*E+2*B*E^(3/8 : ℝ)) ≤ C*E⁻¹^2 := by
  let a := T/2
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨(24/a^4)*exp (B^2/a), by positivity, ?_⟩
  intro E hE
  have hp : 0<E := zero_lt_one.trans_le hE
  have hroot : E^(3/8 : ℝ) ≤ sqrt E := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hE (by norm_num)
  have hy : 2*B*E^(3/8 : ℝ) ≤ a*E+B^2/a := by
    have h := sq_nonneg (a * sqrt E - B)
    have h2 := sq_sqrt hp.le
    have hh0 : 2*B*sqrt E-a*E ≤ B^2/a := by
      apply (le_div_iff₀ ha).mpr
      have ht : a^2*(sqrt E)^2=a^2*E := by rw [h2]
      nlinarith only [h,ht]
    have hh : 2*B*sqrt E ≤ a*E+B^2/a := by linarith only [hh0]
    exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans hh
  have he : -T*E+2*B*E^(3/8 : ℝ) ≤ -a*E+B^2/a := by dsimp [a] at hy ⊢; linarith only [hy]
  have hh := Real.pow_div_factorial_le_exp (a*E) (mul_nonneg ha.le hp.le) 4
  norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat] at hh
  have h4 : E^4 * exp (-(a*E)) ≤ 24/a^4 := by
    rw [Real.exp_neg]
    apply (le_div_iff₀ (pow_pos ha _)).mpr
    rw [mul_right_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    nlinarith only [hh]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (sq_nonneg E)).trans
  rw [Real.exp_add,neg_mul]
  calc E^2*(exp (-(a*E))*exp (B^2/a)) = (E^4*exp (-(a*E)))*(exp (B^2/a)*E⁻¹^2) := by field_simp
       _ ≤ (24/a^4)*(exp (B^2/a)*E⁻¹^2) := mul_le_mul_of_nonneg_right h4 (by positivity)
       _ = _ := by ring

/-- The absolute spectral heat sum has simultaneous exponential decay at
both radial tips on every positive slab. Here the sum runs over the full
charged eigenbasis, with each eigenmode's genuine energy. -/
theorem charged_heat_agmon (J : AngularCharge) (b : ChargedBasis J) {T c : ℝ}
    (hT : 0<T) (hc : 0<c) (hgap : (3*c)^2 < ((J:ℤ):ℝ)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 1, ∀ s ∈ Ioc 0 1,
      let term := fun i => |exp (-T*b.energy i)*b.u i r*b.u i s|
      Summable term ∧ (∑' i, term i) ≤ C*exp (-c/r^3-c/s^3) := by
  let D := ((J:ℤ):ℝ)^2-(3*c)^2
  have hD : 0<D := sub_pos.mpr hgap
  let B := c/D^(3/8 : ℝ)
  have hpB : 0<B := div_pos hc (Real.rpow_pos_of_pos hD _)
  obtain ⟨C,hC,cap⟩ := damped_energy_cost hT B hpB.le
  let A := (6*angularScale J)⁻¹
  have hA : 0 ≤ A := inv_nonneg.mpr (mul_nonneg (by norm_num) (angularScale_pos J).le)
  have trace := (basis_square_trace J b).1
  refine ⟨(C*A^2)*(∑' i,(b.energy i)⁻¹^2),mul_nonneg (mul_nonneg hC (sq_nonneg _))
    (tsum_nonneg fun _ => sq_nonneg _),?_⟩
  intro r hr s hs term
  let wt := exp (-c/r^3-c/s^3)
  let coeff := C*A^2*wt
  have major (i : b.index) : term i ≤ coeff * (b.energy i)⁻¹^2 := by
    let E := b.energy i
    have hE : 1 ≤ E := by
      have := (b.classicalMode i).energy_floor
      dsimp [E]; linarith [sq_nonneg ((J:ℤ):ℝ)]
    have he : 0<E := zero_lt_one.trans_le hE
    have hscale : c*(E/D)^(3/8 : ℝ) = B*E^(3/8 : ℝ) := by
      rw [Real.div_rpow he.le hD.le]; dsimp [B]; ring
    have mode (t : ℝ) (ht : t ∈ Ioc 0 1) :
        |b.u i t| ≤ (E*A)*exp (B*E^(3/8 : ℝ)-c/t^3) := by
      rw [←hscale]
      exact charged_mode_agmon J b hc hgap i t ht
    calc term i = exp (-T*E)*(|b.u i r| * |b.u i s|) := by
           simp only [term,abs_mul,abs_of_pos (exp_pos _),E,mul_assoc]
         _ ≤ exp (-T*E)*(((E*A)*exp (B*E^(3/8 : ℝ)-c/r^3))*((E*A)*exp (B*E^(3/8 : ℝ)-c/s^3))) :=
           mul_le_mul_of_nonneg_left (mul_le_mul (mode r hr) (mode s hs) (abs_nonneg _)
             (mul_nonneg (mul_nonneg he.le hA) (exp_pos _).le)) (exp_pos _).le
         _ = (E^2*exp (-T*E+2*B*E^(3/8 : ℝ)))*(A^2*wt) := by
           simp only [wt,Real.exp_add,Real.exp_sub]; rw [show 2*B*E^(3/8 : ℝ)=
             B*E^(3/8 : ℝ)+B*E^(3/8 : ℝ) by ring,Real.exp_add,
             show -c/r^3=-(c/r^3) by ring,Real.exp_neg]; ring
         _ ≤ (C*E⁻¹^2)*(A^2*wt) := mul_le_mul_of_nonneg_right (cap E hE) (mul_nonneg (sq_nonneg _) (exp_pos _).le)
         _ = coeff*(b.energy i)⁻¹^2 := by dsimp [coeff,E]; ring
  have major_sum := trace.mul_left coeff
  have hterm := Summable.of_nonneg_of_le (fun i => abs_nonneg _) major major_sum
  refine ⟨hterm,(hterm.tsum_le_tsum major major_sum).trans_eq ?_⟩
  rw [tsum_mul_left]; dsimp [coeff,wt]; ring
end UV.MovingChargedDepth

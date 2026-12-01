import UV.ClosedReturnLiftedHeat
import UV.SwitchedPhotonCurrent

/-! Tip estimates on the restricted quadrilateral in the four-hop exchange
proof. Three spatial displacements are independent on a contractible lift. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory UV.SectorPlane UV.NeutralTipMaxwell
open scoped RealInnerProductSpace
open private current_norm from UV.SwitchedPhotonCurrent
open private cosine_full from UV.ClosedReturnFrequency

/-- The three ordered gaps each range from r⁸ to 2r⁸. -/
theorem exchange_time_volume (r : ℝ) :
    (∫ _ : ℝ in r^8..2*r^8, ∫ _ : ℝ in r^8..2*r^8, ∫ _ : ℝ in r^8..2*r^8,(1:ℝ))=r^24 := by
  simp only [intervalIntegral.integral_const,smul_eq_mul]; ring

/-- Four actual heat factors with the Jacobian for the three independent
displacements. The bound is uniform on any bounded rescaled quadrilateral. -/
theorem exchange_heat_window {κ : ℝ} (hk : 0<κ) (M : ℝ) :
    ∃ c>0, ∀ {r : ℝ}, 0<r → ∀ (u : Fin 4→ℝ) (y : Fin 4→Spatial),
    (∀ i,u i∈Icc (1/2:ℝ) 2) → (∀ i,‖y i‖≤M) →
    c/(sqrt r)^3 ≤ (sqrt r)^9 * ∏ i,twoBandDisplacementDensity (sqrt (κ*(r*u i))) (sqrt r • y i) := by
  obtain ⟨a,ha,low⟩ := reverse_lift_density_lower (κ:=2*κ) (u₀:=1/4) (by positivity) (by norm_num) M
  refine ⟨a^4,by positivity,?_⟩
  intro r hr u y hu hy
  let f := fun i => twoBandDisplacementDensity (sqrt (κ*(r*u i))) (sqrt r • y i)
  have each (i) : a≤(sqrt r)^3*f i := by
    have u0 := (hu i).1
    have up : 0<u i := by linarith
    have B := low (u i/2) ⟨by linarith,by linarith [(hu i).2]⟩ 1 ⟨zero_lt_one,le_rfl⟩ (-(y i)) (by simpa using hy i)
    rw [show 2*κ*(u i/2)=κ*u i by ring] at B
    simp only [sqrt_one,one_smul,neg_neg] at B
    dsimp [f]
    rw [show κ*(r*u i)=(κ*u i)*r by ring,rescaled_lift_density (mul_pos hk up) hr]; exact B
  have total := Finset.prod_le_prod (s:=(Finset.univ : Finset (Fin 4)))
    (f:=fun _ => a) (fun _ _ => ha.le) (fun i _ => each i)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_mul_distrib] at total
  rw [div_le_iff₀ (pow_pos (sqrt_pos.mpr hr) 3)]
  convert total using 1; dsimp only [f]; ring

/-- On the small radial window where X≥r/2 and at most two pairs are
occupied, the complete angular killing remains bounded below on gaps of
total duration at most 6r⁸. -/
theorem exchange_angular_lower (ℓ : ℤ) {r a b : ℝ} (hr : 0<r) (hab : a≤b)
    (len : b-a≤6*r^8) (X N : ℝ→ℝ) (mX : Measurable X) (mN : Measurable N)
    (window : ∀ᵐ t ∂volume.restrict (Ioc a b),r/2≤X t ∧ |N t|≤2) :
    exp (-6144*(ℓ:ℝ)^2) ≤ exp (-((ℓ:ℝ)^2)*(∫ t in Ioc a b,(N t)^2*(X t)⁻¹^8)) := by
  let μ := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let K := 4*(2/r)^8
  let f := fun t => (N t)^2*(X t)⁻¹^8
  have nn (t) : 0≤f t := by dsimp [f]; positivity
  have leK : ∀ᵐ t ∂μ,f t≤K := window.mono fun t ht => by
    have lhs : (N t)^2≤4 := by nlinarith [sq_abs (N t),pow_le_pow_left₀ (abs_nonneg (N t)) ht.2 2]
    have rhs : (X t)⁻¹≤2/r := (inv_anti₀ (half_pos hr) ht.1).trans_eq (by field_simp)
    exact mul_le_mul lhs (pow_le_pow_left₀ (inv_nonneg.mpr ((half_pos hr).trans_le ht.1).le) rhs 8)
      (by positivity) (by norm_num)
  have mf : Measurable f := (mN.pow_const 2).mul (mX.inv.pow_const 8)
  have fi := (integrable_const (μ:=μ) K).mono' mf.aestronglyMeasurable
    (leK.mono fun t ht => (Real.norm_of_nonneg (nn t)).le.trans ht)
  have bound := integral_mono_ae fi (integrable_const K) leK
  have mass : μ.real univ=b-a := by simp [μ,measureReal_def,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [integral_const,mass,smul_eq_mul] at bound
  have cap := mul_le_mul_of_nonneg_right len (show 0≤K by dsimp [K]; positivity)
  have val : 6*r^8*K=6144 := by dsimp [K]; field_simp; ring
  have upper := bound.trans (cap.trans_eq val)
  apply exp_le_exp.mpr
  change -6144*(ℓ:ℝ)^2≤-((ℓ:ℝ)^2)*(∫ t,f t ∂μ)
  linarith only [mul_le_mul_of_nonneg_left upper (sq_nonneg (ℓ:ℝ))]

/-- The lower radial comparison after three short time gaps, four spatial
heat factors, n powers of the Wilson cost and d powers of the probe. -/
def exchangeRadialWeight (d n : ℕ) (r : ℝ) :=
  r^4*r^24/(sqrt r)^3 * r^d / (sqrt r)^n

theorem exchange_radial_exponent {r : ℝ} (hr : 0<r) (d n : ℕ) :
    exchangeRadialWeight d n r = r^(53/2+(d:ℝ)-(n:ℝ)/2) := by
  have sq : sqrt r=r^(1/2:ℝ) := sqrt_eq_rpow _
  simp only [exchangeRadialWeight,sq,←rpow_natCast,←rpow_mul hr.le,←rpow_add hr,←rpow_sub hr]
  congr 1; push_cast; ring

theorem exchange_weight_integrable {R : ℝ} (hR : 0<R) (d n : ℕ) :
    IntegrableOn (exchangeRadialWeight d n) (Ioo 0 R) ↔ n<55+2*d := by
  rw [integrableOn_congr_fun (fun r hr => exchange_radial_exponent hr.1 d n) measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h
  · exact_mod_cast (show (n:ℝ)<55+2*(d:ℝ) by linarith)
  · have hh : (n:ℝ)<55+2*(d:ℝ) := by exact_mod_cast h
    linarith

theorem exchange_critical_cutoff {ε R : ℝ} (he : 0<ε) (hR : ε≤R) (d : ℕ) :
    (∫ r in ε..R,exchangeRadialWeight d (55+2*d) r) = log (R/ε) := by
  apply Eq.trans _ (integral_inv_of_pos he (he.trans_le hR))
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hR] at hr
  rw [exchange_radial_exponent (he.trans_le hr.1)]
  push_cast
  rw [show 53/2+(d:ℝ)-(55+2*(d:ℝ))/2 = -1 by ring,Real.rpow_neg_one]

/-- A mode of the full four-chord current with its actual four time phases.
Keep the lifted geometry explicit, so reversing a chord changes its sign. -/
def exchangeCurrent (p : Spatial) (x z : Fin 4 → Spatial) (u t : Fin 4 → ℝ) (ν : ℝ) :=
  ∑ i,chordCurrent p (x i) (z i) (u i) (t i) ν

def exchangeEdgeSize (p z : Spatial) (u : ℝ) :=
  exp (-u*‖p‖)*‖segment ⟪p,z⟫‖*‖transverse p z‖

private theorem exchange_spectral_bounds (p : Spatial) (x z : Fin 4 → Spatial) (u t : Fin 4 → ℝ) (ν : ℝ) :
    let E := fun i => exchangeEdgeSize p (z i) (u i)
    E 0-(E 1+E 2+E 3) ≤ ‖exchangeCurrent p x z u t ν‖ ∧
      ‖exchangeCurrent p x z u t ν‖ ≤ ∑ i,E i := by
  intro E
  let J := fun i => chordCurrent p (x i) (z i) (u i) (t i) ν
  have hn (i) : ‖J i‖=E i := current_norm ..
  have sum : exchangeCurrent p x z u t ν=J 0+(J 1+J 2+J 3) := by
    rw [exchangeCurrent,Fin.sum_univ_four]; dsimp [J]; abel
  have tri := norm_sub_le (exchangeCurrent p x z u t ν) (J 1+J 2+J 3)
  rw [sum,add_sub_cancel_right] at tri
  have others := (norm_add_le (J 1+J 2) (J 3)).trans (add_le_add_right (norm_add_le (J 1) (J 2)) _)
  constructor
  · rw [sum]; linarith only [tri,others,hn 0,hn 1,hn 2,hn 3]
  · simpa only [exchangeCurrent,← hn,J] using norm_sum_le (Finset.univ : Finset (Fin 4)) J


private theorem segment_near_zero {v : ℝ} (hv : |v|≤1/4) : 1/2≤‖segment v‖ := by
  let W := fun t : ℝ => Complex.exp (Complex.I*(v:ℂ)*(t:ℂ))
  have small (t : ℝ) (ht : t∈uIoc (0:ℝ) 1) : ‖W t-1‖≤1/2 := by
    have ht' : t∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
    have bd := mul_le_mul_of_nonneg_left ht'.2 (abs_nonneg v)
    have arg : ‖Complex.I*(v:ℂ)*(t:ℂ)‖≤1/4 := by
      rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_of_nonneg ht'.1.le]
      linarith only [bd,hv]
    exact (Complex.norm_exp_sub_one_le (arg.trans (by norm_num))).trans (by linarith)
  have inte := intervalIntegral.norm_integral_le_of_norm_le_const (C:=1/2) small
  have mW : Continuous W := by dsimp [W]; fun_prop
  change ‖∫ t in (0:ℝ)..1,W t-(1:ℂ)‖ ≤ _ at inte
  rw [intervalIntegral.integral_sub (mW.intervalIntegrable _ _) intervalIntegrable_const] at inte
  simp only [intervalIntegral.integral_const,sub_zero,one_smul,abs_one,mul_one] at inte
  have tri := norm_sub_le (∫ t in (0:ℝ)..1,W t) ((∫ t in (0:ℝ)..1,W t)-1)
  rw [sub_sub_cancel,norm_one] at tri
  change 1/2≤‖∫ t in (0:ℝ)..1,W t‖
  linarith

private theorem segment_off_axis (v : ℝ) : |v| *‖segment v‖≤2 := by
  have eqn := segment_endpoint_identity v
  have sq : (|v| *‖segment v‖)^2≤4 := by
    rw [mul_pow,sq_abs,eqn]; linarith [neg_one_le_cos v]
  nlinarith only [sq,sq_nonneg (|v| *‖segment v‖-2)]

/-- One nearly perpendicular edge keeps a nonzero part of its measured
current. The other three are small when their phase slopes are large.
The conditions on r and on the projected first length are explicit. -/
theorem exchange_projected_gap {r a b M : ℝ} (hr : 0<r) (ha : 0≤a) (hb : 0<b)
    (p : Spatial) (z : Fin 4 → Spatial) (u : Fin 4 → ℝ) (depth : ∀ i,0≤u i)
    (damp : u 0*‖p‖≤4) (near : |⟪p,z 0⟫|≤1/4) (length : a*sqrt r≤‖transverse p (z 0)‖)
    (others : ∀ i : Fin 4,i≠0 → b≤|⟪p,z i⟫| *sqrt r ∧ ‖z i‖≤M*sqrt r)
    (small : 6*M*sqrt r/b≤exp (-4)*a/4) :
    (exp (-4)*a/4)*sqrt r≤exchangeEdgeSize p (z 0) (u 0)-
      (exchangeEdgeSize p (z 1) (u 1)+exchangeEdgeSize p (z 2) (u 2)+exchangeEdgeSize p (z 3) (u 3)) := by
  have first := mul_le_mul (mul_le_mul (exp_le_exp.mpr (by linarith : (-4:ℝ)≤ -u 0*‖p‖))
    (segment_near_zero near) (by norm_num) (exp_pos _).le) length (by positivity) (by positivity)
  have rest (i : Fin 4) (hi : i≠0) : exchangeEdgeSize p (z i) (u i)≤2*M*r/b := by
    let v := ⟪p,z i⟫
    have off := segment_off_axis v
    have geo := (others i hi).1
    have decay := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (depth i) (norm_nonneg p)))
    rw [←neg_mul] at decay
    unfold exchangeEdgeSize
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) decay) (norm_nonneg _)).trans
    rw [le_div_iff₀ hb]
    have amp : ‖segment v‖*b≤2*sqrt r := by
      have h := mul_le_mul_of_nonneg_left geo (norm_nonneg (segment v))
      nlinarith only [h,mul_le_mul_of_nonneg_right off (sqrt_nonneg r)]
    have both := mul_le_mul amp ((transverse_norm_le p (z i)).trans (others i hi).2)
      (norm_nonneg _) (by positivity : 0≤2*sqrt r)
    dsimp only [v] at both
    nlinarith only [both,congrArg (fun x : ℝ => 2*M*x) (sq_sqrt hr.le)]
  have cost := mul_le_mul_of_nonneg_right small (sqrt_nonneg r)
  rw [div_mul_eq_mul_div,mul_assoc _ (sqrt r),←sq,sq_sqrt hr.le] at cost
  change _≤exchangeEdgeSize p (z 0) (u 0) at first
  have rr := add_le_add (add_le_add (rest 1 (by decide)) (rest 2 (by decide))) (rest 3 (by decide))
  have q : 2*M*r/b+2*M*r/b+2*M*r/b=6*M*r/b := by ring
  rw [q] at rr
  have final := sub_le_sub first (rr.trans cost)
  apply le_trans _ final
  apply le_of_eq; ring

/-- On a finite spectral patch, dominance of the first projected chord of
order √r forces an integrated contribution of order r² per mode. The
estimate holds at all four visit times, with no time-coincidence assumption. -/
theorem exchange_shell_mode {r c : ℝ} (hr : 0<r) (hc : 0≤c) (p : Spatial) (hp : 0<‖p‖)
    (shell : ‖p‖≤2/r) (x z : Fin 4→Spatial) (u t : Fin 4→ℝ)
    (gap : c*sqrt r ≤ exchangeEdgeSize p (z 0) (u 0) -
      (exchangeEdgeSize p (z 1) (u 1)+exchangeEdgeSize p (z 2) (u 2)+exchangeEdgeSize p (z 3) (u 3))) :
    let f := fun ν : ℝ => ‖exchangeCurrent p x z u t ν‖^2*(ν^2+‖p‖^2)⁻¹
    Integrable f ∧ c^2*r^2/4≤(∫ ν,f ν)/(2*π) := by
  intro f
  let G := fun ν : ℝ => (ν^2+‖p‖^2)⁻¹
  let M := ∑ i,exchangeEdgeSize p (z i) (u i)
  have iG : Integrable G := UV.RevisionSpectrum.continueCauchy_integrable hp
  have bounds := exchange_spectral_bounds p x z u t
  have nonneg (ν : ℝ) : 0≤G ν := by dsimp [G]; positivity
  have mf : Measurable f := by dsimp [f,exchangeCurrent,chordCurrent]; fun_prop
  have fi := (iG.const_mul (M^2)).mono' mf.aestronglyMeasurable (ae_of_all _ fun ν => by
    rw [Real.norm_of_nonneg (show 0≤f ν by dsimp [f]; positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bounds ν).2 2) (nonneg ν))
  have low := integral_mono (iG.const_mul ((c*sqrt r)^2)) fi (fun ν =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc (sqrt_nonneg _))
      (gap.trans (bounds ν).1) 2) (nonneg ν))
  have mass := cosine_full hp 0
  simp only [abs_zero,mul_zero,cos_zero,one_mul,exp_zero,mul_one] at mass
  change (∫ ν,G ν)=π/‖p‖ at mass
  rw [integral_const_mul,mass,mul_pow,sq_sqrt hr.le] at low
  have scaled := div_le_div_of_nonneg_right low (by positivity : 0≤2*π)
  refine ⟨fi,le_trans ?_ scaled⟩
  have pr := (le_div_iff₀ hr).mp shell
  field_simp [hp.ne',Real.pi_pos.ne']
  nlinarith only [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr pr)]

/-- Summing those contributions on the manuscript's spectral box. The
cardinality hypothesis is stated in physical spatial momentum units. -/
theorem exchange_shell_sum {r c A V : ℝ} (hr : 0<r) (hc : 0≤c) (hV : 0<V)
    (δ : Fin 3→ℝ) (S : Finset OrderedHopWinding) (x z : Fin 4→Spatial) (u t : Fin 4→ℝ)
    (count : A≤(S.card:ℝ)*(sqrt r)^5)
    (patch : ∀ k∈S, let p:=orderedTorusMomentum δ k
      0<‖p‖ ∧ ‖p‖≤2/r ∧ c*sqrt r≤exchangeEdgeSize p (z 0) (u 0)-
        (exchangeEdgeSize p (z 1) (u 1)+exchangeEdgeSize p (z 2) (u 2)+exchangeEdgeSize p (z 3) (u 3))) :
    A*c^2/(8*V*sqrt r) ≤ (∑ k∈S, let p:=orderedTorusMomentum δ k
      (∫ ν : ℝ,‖exchangeCurrent p x z u t ν‖^2*(ν^2+‖p‖^2)⁻¹)/(2*π))/(2*V) := by
  have sum := Finset.sum_le_sum (s:=S) fun k h =>
    (exchange_shell_mode hr hc _ (patch k h).1 (patch k h).2.1 x z u t (patch k h).2.2).2
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  apply le_trans _ (div_le_div_of_nonneg_right sum (by positivity : 0≤2*V))
  have cc := mul_le_mul_of_nonneg_right count (sq_nonneg c)
  have pow5 : (sqrt r)^5=r^2*sqrt r := by rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,sq_sqrt hr.le]
  rw [pow5] at cc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right cc hV.le]

end UV.ClosedReturn

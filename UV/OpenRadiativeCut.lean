import UV.ContinueSourceReviewClassicalPacket
import UV.ContinueWilsonSpinRotation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The one-real-photon cut of the specified open Dirac endpoint at rest.
All momenta and transverse polarizations live on the chosen sector plane. -/

noncomputable section
open UV.SectorPlane UV.FurtherOptical UV.NextOpticalRadial Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
namespace UV.OpenRadiativeCut

private theorem flipped_compression (J U D : DiracMatrix) (a : ℂ)
    (hJ : J*J=1) (hU : U*U=1) (hJU : J*U+U*J=0) (hJD : J*D+D*J=(2*a) • 1) :
    let P := (1/2:ℂ) • (1+J)
    P*U*((1/2:ℂ) • (1+D))*U*P = ((1-a)/2) • P := by
  intro P
  let Q := (1/2:ℂ) • (1-J)
  have comm : J*U = -(U*J) := eq_neg_of_add_eq_zero_left hJU
  have pu : P*U=U*Q := by
    dsimp [P,Q]
    rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_sub,one_mul,mul_one,comm]
    module
  have up : U*P=Q*U := by
    dsimp [P,Q]
    rw [mul_smul_comm,smul_mul_assoc,mul_add,sub_mul,mul_one,one_mul,comm]
    module
  have qj : Q*J = -Q := by
    dsimp [Q]
    rw [smul_mul_assoc,sub_mul,one_mul,hJ]
    module
  have jq : J*Q = -Q := by
    dsimp [Q]
    rw [mul_smul_comm,mul_sub,mul_one,hJ]
    module
  have qq : Q*Q=Q := by
    conv_lhs => rhs; unfold Q
    rw [mul_smul_comm,mul_sub,mul_one,qj]
    module
  have h : -(Q*D*Q) - Q*D*Q = (2*a) • Q := calc
    _ = (Q*J)*D*Q + (Q*D)*(J*Q) := by rw [qj,jq]; noncomm_ring
    _ = Q*(J*D+D*J)*Q := by noncomm_ring
    _ = _ := by rw [hJD,mul_smul_comm (2*a) Q (1:DiracMatrix),mul_one,smul_mul_assoc (2*a) Q Q,qq]
  have qdq : Q*D*Q=(-a) • Q := by
    linear_combination (norm := module) (-1/2:ℂ) • h
  have inner : Q*((1/2:ℂ) • (1+D))*Q = ((1-a)/2) • Q := by
    rw [mul_smul_comm (1/2:ℂ) Q (1+D),smul_mul_assoc (1/2:ℂ) (Q*(1+D)) Q,mul_add,mul_one,add_mul,qq,qdq]
    module
  calc
    _ = U*(Q*((1/2:ℂ) • (1+D))*Q)*U := by
      rw [pu,mul_assoc _ U P,up]
      simp only [mul_assoc]
    _ = ((1-a)/2) • (U*Q*U) := by rw [inner,mul_smul_comm ((1-a)/2) U Q,smul_mul_assoc ((1-a)/2) (U*Q) U]
    _ = _ := by rw [←pu,mul_assoc,hU,mul_one]

/-- Spin response for one real spatial unit polarization and the outgoing positive-frequency
band at momentum minus k. The identity acts on both rest spin states. -/
theorem rest_polarization_row {m : ℝ} (hm : 0<m) (k : Spatial) (u : UnitVector Spatial) :
    let P := seaEnergyBand true m 0
    let U := diracSlash (spinCoefficients 0 1 u)
    P*U*seaEnergyBand true m (-k)*U*P =
      (((1-m/energy m k)/2:ℝ):ℂ) • P := by
  intro P U
  let J := diracSlash massAxis
  let w := coefficients m 0 (-k)
  have hJ : J*J=1 := by simp [J,diracSlash_sq,massAxis]
  have hU : U*U=1 := by simp [U,diracSlash_sq,spinCoefficients_norm_sq]
  have hJU := wilson_slash_anticommutator massAxis (spinCoefficients 0 1 u)
  have e : ⟪massAxis, spinCoefficients 0 1 u⟫=0 := by
    simp [massAxis,EuclideanSpace.inner_single_left,spinCoefficients]
  rw [e] at hJU
  simp only [mul_zero,Complex.ofReal_zero,zero_smul] at hJU
  have w0 : w 0 = m/energy m k := by
    change diagonal m 0 (-k)/energy m (-k) = _
    have den : energy m (-k) = energy m k := by simp [energy]
    simp [FurtherOptical.diagonal,attenuation,energy_sq,sqrt_sq hm.le,den]
  have hJD := wilson_slash_anticommutator massAxis w
  have mw : ⟪massAxis,w⟫ = m/energy m k := by simpa [massAxis,EuclideanSpace.inner_single_left] using w0
  rw [mw,Complex.ofReal_mul,Complex.ofReal_ofNat] at hJD
  have band (v : DiracMomentum) : 1-projector v = (1/2:ℂ) • (1+diracSlash v) := by unfold projector; module
  have p : P = (1/2:ℂ) • (1+J) := by
    dsimp [P,seaEnergyBand]
    rw [coefficients_zero hm,band]
  rw [p,seaEnergyBand,if_pos rfl,band]
  simpa only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]
    using flipped_compression J U (diracSlash w) _ hJ hU hJU hJD

/-- The two orthonormal physical polarizations are summed in one fixed intrinsic
spatial plane perpendicular to k. Their squared response is independent of the frame. -/
theorem transverse_spin_sum {m : ℝ} (hm : 0<m) (k : Spatial) (u : Fin 2 → UnitVector Spatial)
    (_htrans : ∀ i, ⟪k,(u i).val⟫=0) (_horth : ⟪(u 0).val,(u 1).val⟫=0) :
    let P := seaEnergyBand true m 0
    (∑ i, let U := diracSlash (spinCoefficients 0 1 (u i)); P*U*seaEnergyBand true m (-k)*U*P) =
      (((energy m k-m)/energy m k:ℝ):ℂ) • P := by
  intro P
  dsimp only [P]
  rw [Fin.sum_univ_two,rest_polarization_row hm k (u 0),rest_polarization_row hm k (u 1),←add_smul]
  congr 1
  push_cast
  field_simp [(Complex.ofReal_ne_zero.mpr (energy_pos hm k).ne')]
  ring

/-- On-shell geo-momentum magnitude at spatial modulus r in natural units. -/
def E (m r : ℝ) := sqrt (m^2+r^2)

/-- The radial rest-frame weight after the angular integral in the one-photon phase space. -/
def density (e m r : ℝ) := e^2/(4*π^2) * (r*(E m r-m)/(E m r*(E m r+r-m)^2))

private theorem energy_bounds {m r : ℝ} (hm : 0<m) (hr : 0≤r) :
    m ≤ E m r ∧ r ≤ E m r ∧ E m r ≤ m+r := by
  have h : (E m r)^2=m^2+r^2 := sq_sqrt (by positivity)
  have hp : 0≤E m r := sqrt_nonneg _
  exact ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg m], by nlinarith [mul_nonneg hm.le hr]⟩

private theorem rational_density (e : ℝ) {m r : ℝ} (hm : 0<m) (hr : 0<r) :
    density e m r = e^2/(4*π^2)*r / ((E m r+m)*E m r*(1+r/(E m r+m))^2) := by
  have h := energy_bounds hm hr.le
  have hp := hm.trans_le h.1
  have e1 : E m r-m=r^2/(E m r+m) := by
    apply (eq_div_iff (add_pos hp hm).ne').mpr
    nlinarith [show (E m r)^2=m^2+r^2 from sq_sqrt (by positivity)]
  have e2 : E m r+r-m = r*(1+r/(E m r+m)) := by linarith only [e1,show r*(1+r/(E m r+m))=r+r^2/(E m r+m) by ring]
  unfold density
  rw [e2,e1]
  field_simp

theorem infrared_bound (e : ℝ) {m r : ℝ} (hm : 0<m) (hr : 0<r) :
    0≤density e m r ∧ density e m r ≤ e^2/(8*π^2*m^2)*r := by
  have h := energy_bounds hm hr.le
  have ep := hm.trans_le h.1
  have a : 1 ≤ 1+r/(E m r+m) := le_add_of_nonneg_right (by positivity)
  have b : 2*m^2 ≤ (E m r+m)*E m r*(1+r/(E m r+m))^2 := by
    apply le_trans _ (le_mul_of_one_le_right (mul_nonneg (by positivity) ep.le) (one_le_pow₀ a))
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (show 0≤E m r+2*m by positivity)]
  rw [rational_density e hm hr]
  refine ⟨by positivity, ?_⟩
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<2*m^2) b).trans_eq
  ring

/-- The exact hard coefficient of the cut, including charge and phase-space normalization. -/
theorem scaled_density_limit (e : ℝ) {m : ℝ} (hm : 0<m) :
    Tendsto (fun r => r*density e m r) atTop (𝓝 (e^2/(16*π^2))) := by
  let F (x : ℝ) := sqrt (1+x^2)
  let G (x : ℝ) := e^2/(4*π^2) * ((F x-x)/(F x*(F x+1-x)^2))
  have cf : Continuous F := by dsimp [F]; fun_prop
  have cg : ContinuousAt G 0 := by
    unfold G
    apply continuousAt_const.mul
    exact (cf.continuousAt.sub continuousAt_id).div
      (cf.continuousAt.mul (((cf.continuousAt.add continuousAt_const).sub continuousAt_id).pow 2))
      (by norm_num [F])
  have g0 : G 0=e^2/(16*π^2) := by dsimp [G,F]; norm_num; ring
  have small : Tendsto (fun r : ℝ => m/r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul m
  rw [←g0]
  apply (cg.tendsto.comp small).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have h := energy_bounds hm hr.le
  have fact : F (m/r)=E m r/r := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (hm.trans_le h.1).le hr.le)).2
    rw [div_pow, div_pow]
    field_simp
    nlinarith [show (E m r)^2=m^2+r^2 from sq_sqrt (by positivity)]
  change G (m/r)=r*density e m r
  unfold G density
  rw [fact, show E m r/r + 1-m/r=(E m r+r-m)/r by field_simp,
    show E m r/r-m/r=(E m r-m)/r by ring]
  field_simp

/-- The tail on every ray starting at finite positive R has infinite absolute
weight at nonzero charge. -/
theorem radiative_tail_not_integrable {e m R : ℝ} (he : e≠0) (hm : 0<m) (hR : 0<R) :
    ¬IntegrableOn (density e m) (Ioi R) := by
  intro hI
  let c := e^2/(32*π^2)
  have hc : 0<c := by dsimp [c]; positivity
  have hc' : c<e^2/(16*π^2) := by
    have eq : e^2/(16*π^2)=2*c := by dsimp [c]; ring
    linarith
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((scaled_density_limit e hm).eventually_const_lt hc')
  let U := max R A
  have hU := hR.trans_le (le_max_left R A)
  have h := hI.mono_set (Ioi_subset_Ioi (le_max_left R A))
  have hi : IntegrableOn (fun r : ℝ => c*r⁻¹) (Ioi U) := by
    apply h.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi U) measurableSet_Ioi] with r hr
    have p := hU.trans hr
    have q := hA r ((le_max_right R A).trans hr.le)
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_pos.mpr p).le),←div_eq_mul_inv]
    exact (div_le_iff₀ p).mpr (by linarith)
  have inv : IntegrableOn (fun r : ℝ => r^(-1:ℝ)) (Ioi U) := by
    simpa only [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul,Real.rpow_neg_one] using hi.const_mul c⁻¹
  exact (lt_irrefl (-1:ℝ)) ((integrableOn_Ioi_rpow_iff hU).mp inv)

private theorem energy_band_properties {m : ℝ} (hm : 0<m) (k : Spatial) :
    let B := seaEnergyBand true m k
    B.conjTranspose=B ∧ B*B=B := by
  intro B
  let F := projector (coefficients m 0 k)
  change (1-F).conjTranspose=1-F ∧ (1-F)*(1-F)=1-F
  constructor
  · simp [F, Matrix.conjTranspose_sub, projector_adjoint]
  · have h : F*F=F := projector_idempotent _ (coefficients_norm_sq hm le_rfl k)
    simp only [sub_mul,mul_sub,mul_one,one_mul,h]
    abel

/-- The physical spin sum is the Gram matrix of the signed open rows. -/
theorem polarizations_gram {m : ℝ} (hm : 0<m) (k : Spatial) (u : Fin 2 → UnitVector Spatial)
    (ht : ∀ i, ⟪k,(u i).val⟫=0) (ho : ⟪(u 0).val,(u 1).val⟫=0) :
    let P := seaEnergyBand true m 0
    let A := fun i => seaEnergyBand true m (-k)*diracSlash (spinCoefficients 0 1 (u i))*P
    (∑ i, (A i).conjTranspose*A i)=(((energy m k-m)/energy m k:ℝ):ℂ) • P := by
  intro P A
  have hP := (energy_band_properties hm 0).1
  obtain ⟨hb,hbb⟩ := energy_band_properties hm (-k)
  apply Eq.trans _ (transverse_spin_sum hm k u ht ho)
  apply Finset.sum_congr rfl
  intro i _
  let B := seaEnergyBand true m (-k)
  let U := diracSlash (spinCoefficients 0 1 (u i))
  have hu : U.conjTranspose=U := slash_adjoint _
  change (B*U*P).conjTranspose*(B*U*P)=P*U*B*U*P
  change P.conjTranspose=P at hP
  change B.conjTranspose=B at hb
  change B*B=B at hbb
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hP,hb,hu]
  calc
    _ = P*U*(B*B)*U*P := by noncomm_ring
    _ = _ := by rw [hbb]

/-- Rest positive-band resolvent restricted to its prepared spin space. -/
theorem positive_rest_denominator {m r : ℝ} (hm : 0<m) (hr : 0<r) :
    let P := seaEnergyBand true m 0
    let J := diracSlash massAxis
    (((E m r+r:ℝ):ℂ) • (1:DiracMatrix) - (m:ℂ) • J) *
      (((E m r+r-m:ℝ):ℂ)⁻¹ • P) = P := by
  intro P J
  have hj : J*J=1 := by simp [J,diracSlash_sq,massAxis]
  have hP : P=(1/2:ℂ) • (1+J) := by
    change 1-projector (coefficients m 0 0)=_
    rw [coefficients_zero hm,projector]
    module
  have jp : J*P=P := by rw [hP,mul_smul_comm,mul_add,mul_one,hj,add_comm J]
  have hd : (E m r+r-m:ℝ) ≠ 0 := by linarith [(energy_bounds hm hr.le).1]
  rw [mul_smul_comm _ _ P,sub_mul,smul_mul_assoc,one_mul,smul_mul_assoc,jp]
  rw [← sub_smul,smul_smul,←Complex.ofReal_sub,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd),one_smul]

/-- Reduction of the source's d³k/((2π)³ 2|k|) phase space against an arbitrary
radial test, using the actual spatial volume on the locked plane. -/
theorem tested_phase_space (e m : ℝ) (w : ℝ → ℝ) :
    (∫ k : Spatial, let r := ‖k‖
      w r * e^2 / ((2*π)^3*(2*r)) *
        ((E m r-m)/E m r) / (E m r+r-m)^2) =
      ∫ r in Ioi 0, w r*density e m r := by
  let f (r : ℝ) := w r * e^2 / ((2*π)^3*(2*r)) *
    ((E m r-m)/E m r) / (E m r+r-m)^2
  change (∫ k : Spatial, f ‖k‖) = _
  have h := integral_fun_norm_addHaar (volume : Measure Spatial) f
  have hV : (volume : Measure Spatial).real (Metric.ball 0 1)=4*π/3 := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity : 0≤π*4/3)]
    ring
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,hV,nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul] at h
  rw [h,←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 3*(4*π/3*(r^2*f r))=w r*density e m r
  dsimp [f,density]
  field_simp [show r≠0 from (show 0<r from hr).ne']
  ring

/-- Leading positive one-photon measure on the radial cut parameter.
Finite radial windows correspond to finite spectral windows since the rest-frame
sum of the two shell magnitudes is E₍ᵣ₎+r. -/
def radialMeasure (e m : ℝ) : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal (density e m r))

theorem radial_tail_mass {e m R : ℝ} (he : e≠0) (hm : 0<m) (hR : 0<R) :
    radialMeasure e m (Ioi R)=⊤ := by
  rw [radialMeasure, withDensity_apply _ measurableSet_Ioi]
  by_contra h
  apply radiative_tail_not_integrable he hm hR
  have meas : Measurable (density e m) := by unfold density E; fun_prop
  refine ⟨meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).mpr (lt_top_iff_ne_top.mpr h)⟩
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi R) measurableSet_Ioi] with r hr
  exact (infrared_bound e hm (hR.trans hr)).1

/-- A sequence of positive continuum measures with uniformly bounded rescaled
high-frequency spectral mass cannot have this leading cut even as a *lower* limit on each
finite radial window. The measures may also carry atoms. -/
theorem bounded_spectral_tail_obstruction {m R : ℝ} (hm : 0<m) (hR : 0<R)
    (ν : ℕ → Measure ℝ) {C : ℝ≥0∞} (hC : C≠⊤)
    (hbudget : ∀ᶠ j in atTop, ν j (Ioi R) ≤ C) :
    ¬∀ N : ℕ, radialMeasure 1 m (Ioc R (N:ℝ)) ≤ liminf (fun j => ν j (Ioc R (N:ℝ))) atTop := by
  intro hl
  let W (N : ℕ) := Ioc R (N:ℝ)
  have hW : Monotone W := fun i j h => Ioc_subset_Ioc_right (by exact_mod_cast h)
  have he : (⋃ n, W n) = Ioi R := by
    ext x
    simp only [mem_iUnion, W, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨n,hr,_⟩
      exact hr
    · intro hr
      exact ⟨⌈x⌉₊,hr,Nat.le_ceil _⟩
  have hN (N : ℕ) : radialMeasure 1 m (W N) ≤ C := by
    apply (hl N).trans
    apply liminf_le_of_frequently_le'
    exact (hbudget.mono fun j hj => (measure_mono (show W N ⊆ Ioi R from fun _ h => h.1)).trans hj).frequently
  have upper : radialMeasure 1 m (Ioi R) ≤ C := by
    rw [←he,hW.measure_iUnion]
    exact iSup_le hN
  rw [radial_tail_mass one_ne_zero hm hR] at upper
  exact hC (top_unique upper)

end UV.OpenRadiativeCut

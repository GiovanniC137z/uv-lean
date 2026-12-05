import UV.MovingGaussPhysicalGauge

/-! The canonical electric momentum on the Gauss orbit. A real longitudinal
vector-potential quadrature w along the unit wave vector is the gradient of
the scalar quadrature iw/|p|. Its -i Schrödinger derivative therefore gives
the longitudinal electric field itself, before its divergence or energy is
evaluated. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace UV.MovingGauss
open UV.SectorPlane

def realQuadrature (p : Spatial) (z : ℂ) (x : Spatial) : ℝ := (z*phase (-⟪p,x⟫_ℝ)).re

theorem quadrature_gradient (p x v : Spatial) (z : ℂ) :
    HasDerivAt (fun t : ℝ => realQuadrature p z (x+t • v))
      (realQuadrature p (-Complex.I*(⟪p,v⟫_ℝ:ℂ)*z) x) 0 := by
  have hl : HasDerivAt (fun s : ℝ => -⟪p,x+s • v⟫_ℝ) (-⟪p,v⟫_ℝ) 0 := by
    simp_rw [inner_add_right,real_inner_smul_right]
    simpa only [Pi.neg_apply,id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const ⟪p,v⟫_ℝ).const_add ⟪p,x⟫_ℝ).neg
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((phase_deriv hl).const_mul z)
  apply h.congr_deriv
  simp only [realQuadrature,Complex.reCLM_apply,zero_smul,add_zero,Complex.ofReal_neg]
  congr 1
  ring

/-- A pure longitudinal displacement of the vector potential in the *unit*
direction p/|p|. Testing any spatial v yields the correct gradient; this fixes
the sign i and reciprocal length in its scalar gauge primitive. -/
theorem longitudinal_primitive {p : Spatial} (hp : 0<‖p‖) (x v : Spatial) (w : ℂ) :
    HasDerivAt (fun t : ℝ => realQuadrature p (Complex.I*w/(‖p‖:ℂ)) (x+t • v))
      (⟪‖p‖⁻¹ • p,v⟫_ℝ * realQuadrature p w x) 0 := by
  apply (quadrature_gradient p x v _).congr_deriv
  rw [real_inner_smul_left]
  unfold realQuadrature
  have h : -Complex.I * (↑⟪p,v⟫_ℝ : ℂ) * (Complex.I*w/(‖p‖:ℂ)) * phase (-⟪p,x⟫_ℝ) =
      ((‖p‖⁻¹*⟪p,v⟫_ℝ:ℝ):ℂ)*(w*phase (-⟪p,x⟫_ℝ)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
    linear_combination -(⟪p,v⟫_ℝ:ℂ)*w*phase (-⟪p,x⟫_ℝ)* Complex.I_mul_I
  rw [h,Complex.re_ofReal_mul]

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

def unitOrbit (L : G →ₗ[ℝ] ℝ) (g : G) : ℂ := phase (L g)

theorem unitOrbit_gauss (L : G →ₗ[ℝ] ℝ) : Gauss L (unitOrbit L) := by
  apply (gauss_iff _ _).mpr
  simp [unitOrbit]

/-- The two real canonical momentum components are paired as Re(w Ehat):
w=1 extracts Re Ehat, and w=-i extracts Im Ehat. The derivative is taken at the
zero longitudinal field. The unit orbit phase is the multiplier on an arbitrary
transverse wave function. -/
def momentumQuadrature (L : G →ₗ[ℝ] ℝ) (test : ℂ → G) (k : ℝ) (w : ℂ) : ℂ :=
  -Complex.I * deriv (fun t : ℝ => unitOrbit L (t • test (Complex.I*w/(k:ℂ)))) 0

def canonicalLongitudinal (L : G →ₗ[ℝ] ℝ) (test : ℂ → G) (k : ℝ) : ℂ :=
  momentumQuadrature L test k 1 + Complex.I*momentumQuadrature L test k (-Complex.I)

theorem canonical_longitudinal_coefficient (L : G →ₗ[ℝ] ℝ) (test : ℂ → G)
    {k : ℝ} (hk : 0<k) (charge : ℂ) (h : ∀ z, L (test z) = (z*charge).re) :
    canonicalLongitudinal L test k = Complex.I*charge/(k:ℂ) := by
  have hm (w : ℂ) : momentumQuadrature L test k w = (((Complex.I*w/(k:ℂ))*charge).re : ℂ) := by
    have H := unitOrbit_gauss L 0 (test (Complex.I*w/(k:ℂ)))
    simp only [zero_add,unitOrbit,map_zero,phase_zero,one_mul] at H
    change -Complex.I * deriv (fun t : ℝ => phase (L (t • test (Complex.I*w/(k:ℂ))))) 0 = _
    rw [H.deriv,h]
    linear_combination -((((Complex.I*w/(k:ℂ))*charge).re:ℝ):ℂ)*Complex.I_mul_I
  rw [canonicalLongitudinal,hm,hm]
  have hc : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have h1 : Complex.I*1/(k:ℂ)*charge = (Complex.I*charge)/(k:ℂ) := by ring
  have h2 : Complex.I*(-Complex.I)/(k:ℂ)*charge = charge/(k:ℂ) := by
    rw [mul_neg,Complex.I_mul_I,neg_neg]; ring
  rw [h1,h2,Complex.div_ofReal_re,Complex.div_ofReal_re]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- Canonical -div E on the Fourier slot. A freely chosen transverse electric
component is allowed. Its longitudinal component is derived by the two orbit
derivatives, rather than given by a modewise Gauss equation. -/
theorem canonical_minus_divergence (L : G →ₗ[ℝ] ℝ) (test : ℂ → G) {k : ℝ} (hk : 0<k)
    (charge : ℂ) (h : ∀ z, L (test z) = (z*charge).re) (u : UnitVector Polarization)
    (E : Polarization) (hE : ⟪u.val,E⟫_ℂ = 0) :
    -Complex.I*(k:ℂ)*⟪u.val,E + canonicalLongitudinal L test k • u.val⟫_ℂ = charge := by
  have hu : ⟪u.val,u.val⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,u.property]; norm_num
  rw [inner_add_right,inner_smul_right,hE,zero_add,hu,mul_one,canonical_longitudinal_coefficient L test hk charge h]
  field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
  linear_combination -charge * Complex.I_mul_I

/-- Full Gauss electric energy of the physical orbit, once the given real
test is evaluated on the Poisson readout. The only unrestricted input
electric field is transverse. No modewise divergence equation is assumed. -/
theorem orbit_electric_energy {Y C : Type*} [MeasurableSpace C] (O : Occupied C)
    (L : Fin 3 → ℝ) {d V : ℝ} (hd : 0<d) (hδ : ∀ i,d ≤ 2*Real.pi/L i) (hV : 0<V)
    {a : Y → ℝ} (hpos : ∀ y,0<a y) (e : ℝ) (m : Y×C)
    (test : NonzeroMode → ℂ → smoothGauge L)
    (hread : ∀ k z x, poissonReadout (fun i => 2*Real.pi/L i)
        (torusGaugeCoefficients L (fun i => 2*Real.pi/L i) (test k z)).val x (a m.1) =
      measuredCharacter (a m.1) (orderedTorusMomentum (fun i => 2*Real.pi/L i) k.val) x z)
    (E : NonzeroMode → Polarization) (hE : ∀ k, ⟪(modeUnit hd hδ k).val,E k⟫_ℂ = 0) :
    let δ := fun i => 2*Real.pi/L i
    let N := (O.gaussGenerator hd hδ hpos e m).comp (torusGaugeCoefficients L δ)
    let P := fun k : NonzeroMode => E k + canonicalLongitudinal N (test k) (poissonModeRadius δ k) • (modeUnit hd hδ k).val
    (∑' k, ENNReal.ofReal (‖P k‖^2/(2*V))) =
      (∑' k, ENNReal.ofReal (‖E k‖^2/(2*V))) + ENNReal.ofReal (O.coulomb δ a e V m) := by
  intro δ N P
  let n := O.count m.2
  let s (j : Fin n) := O.sign j m.2
  let x (j : Fin n) := O.point j m.2
  let p (k : NonzeroMode) := orderedTorusMomentum δ k.val
  have hr (k : NonzeroMode) (z : ℂ) : N (test k z) =
      (z * (((e*Real.exp (-(a m.1)*‖p k‖):ℝ):ℂ)*chargeMode s x (p k))).re := by
    have f := measured_generator e (a m.1) (p k) s x z
    have he : N (test k z) = configGenerator e (measuredCharacter (a m.1) (p k)) s x z := by
      simp only [N,Occupied.gaussGenerator, LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,
        smul_eq_mul,poissonEvaluation,LinearMap.coe_mk,AddHom.coe_mk,δ,hread,configGenerator_apply]
      change e * (∑ j ∈ Finset.range n, O.sign j m.2 * measuredCharacter (a m.1) (p k) (O.point j m.2) z) = _
      dsimp only [s,x]
      rw [←Fin.sum_univ_eq_sum_range]
    rw [he,f]
    rw [show z * (↑(e*Real.exp (-(a m.1)*‖p k‖)) * chargeMode s x (p k)) =
        (↑(e*Real.exp (-(a m.1)*‖p k‖)):ℂ) * (z*chargeMode s x (p k)) by ring,Complex.re_ofReal_mul]
  have max (k : NonzeroMode) : -Complex.I*(‖p k‖:ℂ)*⟪(modeUnit hd hδ k).val,P k⟫_ℂ =
      ↑(e*Real.exp (-(a m.1)*‖p k‖))*chargeMode s x (p k) :=
    canonical_minus_divergence N (test k) (hd.trans_le (ordered_torus_gap hd hδ k.property)) _ (hr k) _ _ (hE k)
  have hu k : ⟪(modeUnit hd hδ k).val,(modeUnit hd hδ k).val⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,(modeUnit hd hδ k).property]; norm_num
  have hproj (k : NonzeroMode) : P k - ⟪(modeUnit hd hδ k).val,P k⟫_ℂ • (modeUnit hd hδ k).val = E k := by
    simp [P,inner_add_right,inner_smul_right,hE,hu]
  have hc := configuration_coulomb_summable hd hδ (hpos m.1) e V s x
  rw [torus_gauss_energy hd hδ hV e (a m.1) s x P max]
  simp_rw [hproj]
  congr 1
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hc).symm

def Occupied.canonicalEnergy {Y C : Type*} [MeasurableSpace C] (O : Occupied C)
    (L : Fin 3 → ℝ) {d : ℝ} (hd : 0<d) (hδ : ∀ i,d ≤ 2*Real.pi/L i)
    {a : Y → ℝ} (hpos : ∀ y,0<a y) (e V : ℝ) (test : NonzeroMode → ℂ → smoothGauge L) (m : Y×C) : ℝ :=
  let δ := fun i => 2*Real.pi/L i
  let N := (O.gaussGenerator hd hδ hpos e m).comp (torusGaugeCoefficients L δ)
  (∑' k, ENNReal.ofReal (‖canonicalLongitudinal N (test k) (poissonModeRadius δ k) • (modeUnit hd hδ k).val‖^2/(2*V))).toReal

theorem orbit_longitudinal_energy_eq {Y C : Type*} [MeasurableSpace C] (O : Occupied C)
    (L : Fin 3 → ℝ) {d V : ℝ} (hd : 0<d) (hδ : ∀ i,d ≤ 2*Real.pi/L i) (hV : 0<V)
    {a : Y → ℝ} (hpos : ∀ y,0<a y) (e : ℝ) (m : Y×C)
    (test : NonzeroMode → ℂ → smoothGauge L)
    (hread : ∀ k z x, poissonReadout (fun i => 2*Real.pi/L i)
        (torusGaugeCoefficients L (fun i => 2*Real.pi/L i) (test k z)).val x (a m.1) =
      measuredCharacter (a m.1) (orderedTorusMomentum (fun i => 2*Real.pi/L i) k.val) x z) :
    O.canonicalEnergy L hd hδ hpos e V test m = O.coulomb (fun i => 2*Real.pi/L i) a e V m := by
  have hh := orbit_electric_energy O L hd hδ hV hpos e m test hread (fun _ => 0) (fun _ => by simp)
  have hn : 0 ≤ O.coulomb (fun i => 2*Real.pi/L i) a e V m := by
    apply tsum_nonneg
    intro k
    positivity
  unfold Occupied.canonicalEnergy
  simpa [ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal hh

theorem canonical_momentum_on_state (L : G →ₗ[ℝ] ℝ) (f : G → ℂ) (hf : Gauss L f)
    (g u : G) :
    -Complex.I*deriv (fun t : ℝ => f (g+t • u)) 0 = (L u:ℂ) * f g := by
  rw [(hf g u).deriv]
  linear_combination -((L u:ℂ)*f g)*Complex.I_mul_I

end UV.MovingGauss

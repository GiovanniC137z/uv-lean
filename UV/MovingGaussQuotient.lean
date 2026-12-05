import UV.NeutralTipCoulombModes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-! Longitudinal Gauss orbits at fixed normal readout. The gauge coordinate is
a real vector space. On a finite position sector the generator is the sum
of the signed, smoothed point evaluations. -/

noncomputable section
namespace UV.MovingGauss
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

def phase (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_cancel (s : ℝ) : phase (-s) * phase s = 1 := by
  rw [←phase_add, neg_add_cancel, phase_zero]

@[simp] theorem phase_norm (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I s

theorem phase_deriv {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => phase (f s)) (phase (f t) * ((f':ℂ) * Complex.I)) t := by
  exact (h.ofReal_comp.mul_const Complex.I).cexp

/-- The Gauss constraint is imposed in every real longitudinal direction,
including directions outside any fixed cylinder. -/
def Gauss (L : G →ₗ[ℝ] ℝ) (Ψ : G → ℂ) : Prop :=
  ∀ χ u, HasDerivAt (fun t : ℝ => Ψ (χ + t • u)) (Ψ χ * ((L u : ℂ) * Complex.I)) 0

theorem gauss_iff (L : G →ₗ[ℝ] ℝ) (Ψ : G → ℂ) :
    Gauss L Ψ ↔ ∀ χ, Ψ χ = phase (L χ) * Ψ 0 := by
  constructor
  · intro h χ
    have hψ (s : ℝ) : HasDerivAt (fun t : ℝ => Ψ (t • χ)) (Ψ (s • χ) * ((L χ : ℂ) * Complex.I)) s := by
      have H := (h (s • χ) χ).scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
      simpa only [Function.comp_def, id_eq, ← add_smul, add_sub_cancel, one_smul] using H
    let f (s : ℝ) := phase (-(s*L χ)) * Ψ (s • χ)
    have hf (s : ℝ) : HasDerivAt f 0 s := by
      have H := (phase_deriv (((hasDerivAt_id s).mul_const (L χ)).neg)).mul (hψ s)
      convert H using 1
      dsimp
      push_cast
      ring
    have HC := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) 1 0
    simp only [f,one_mul,one_smul,zero_mul,neg_zero,phase_zero,zero_smul] at HC
    rw [←HC, ← mul_assoc, mul_comm (phase (L χ)), phase_cancel, one_mul]
  · intro h χ u
    simp_rw [h (χ + _ • u), map_add, map_smul, smul_eq_mul]
    have H := (phase_deriv (((hasDerivAt_id (0:ℝ)).mul_const (L u)).const_add (L χ))).mul_const (Ψ 0)
    convert H using 1
    simp [h χ]
    ring

/-- The derivative connection in a normal chart applied to the longitudinal
phase times a section. Valid separately in the radial and angular directions. -/
theorem moving_normal_covariant_derivative {γ : ℝ → ℝ} {ψ : ℝ → ℂ} {t α : ℝ} {v : ℂ}
    (hγ : HasDerivAt γ α t) (hψ : HasDerivAt ψ v t) :
    deriv (fun s => phase (γ s)*ψ s) t - (α:ℂ)*Complex.I*(phase (γ t)*ψ t) =
      phase (γ t)*v := by
  rw [((phase_deriv hγ).fun_mul hψ).deriv]
  ring

/-- The reduced and dressed endpoint factors have the same complex matrix
element even when the incoming and outgoing charge configurations differ. -/
theorem dressed_endpoint_matrix (α β : ℝ) (z O w : ℂ) :
    conj (phase β * z) * ((phase β * O * phase (-α)) * (phase α * w)) =
      conj z * (O * w) := by
  have h : conj (phase β) = phase (-β) := by simp [phase, ←Complex.exp_conj]
  rw [map_mul,h]
  calc
    _ = (phase (-β) * phase β) * (phase (-α) * phase α) * (conj z * (O * w)) := by ring
    _ = _ := by rw [phase_cancel,phase_cancel,one_mul,one_mul]

/-- Signed sum of smoothed point evaluations on the entire position sector. -/
def configGenerator {I X : Type*} [Fintype I] (e : ℝ)
    (measured : X → G →ₗ[ℝ] ℝ) (sign : I → ℝ) (pos : I → X) : G →ₗ[ℝ] ℝ :=
  e • ∑ j, sign j • measured (pos j)

theorem configGenerator_apply {I X : Type*} [Fintype I] (e : ℝ)
    (measured : X → G →ₗ[ℝ] ℝ) (sign : I → ℝ) (pos : I → X) (χ : G) :
    configGenerator e measured sign pos χ = e * ∑ j, sign j * measured (pos j) χ := by
  simp [configGenerator,LinearMap.sum_apply]

/-- Restriction to zero longitudinal connection with inverse the Gauss solution. -/
def restrictionEquiv {X : Type*} (L : X → G →ₗ[ℝ] ℝ) :
    {Ψ : X → G → ℂ // ∀ x, Gauss (L x) (Ψ x)} ≃ (X → ℂ) where
  toFun F x := F.val x 0
  invFun f := ⟨fun x χ => phase (L x χ) * f x, fun x => (gauss_iff _ _).mpr fun χ => by simp⟩
  left_inv F := Subtype.ext (funext fun x => funext fun χ => ((gauss_iff _ _).mp (F.property x) χ).symm)
  right_inv f := funext (fun _ => by simp)

theorem dressed_norm {X : Type*} (L : X → G →ₗ[ℝ] ℝ) (ψ : X → ℂ) (x : X) (χ : G) :
    ‖((restrictionEquiv L).symm ψ).val x χ‖ = ‖ψ x‖ := by
  change ‖phase _ * _‖ = _
  simp

/-- Adding a pure spatial gradient at the same normal readout contributes only
the phase of the endpoint difference on the actual lifted Wilson chord. -/
theorem wilson_gradient_endpoint (e field : ℝ) {g dg : ℝ → ℝ}
    (h : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt g (dg t) t)
    (hi : IntervalIntegrable dg volume 0 1) :
    phase (e * (field + ∫ t in (0:ℝ)..1, dg t)) =
      phase (e * g 1) * phase (e*field) * phase (-(e*g 0)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi, ←phase_add, ←phase_add]
  congr 1
  ring

abbrev Polarization := EuclideanSpace ℂ (Fin 3)

/-- Fourier Gauss law fixes the longitudinal electric component. The projection
uses the unit momentum vector and the inverse divergence i/|p|. -/
theorem maxwell_gauss_mode (u : UV.SectorPlane.UnitVector Polarization) (E : Polarization)
    (e a : ℝ) {k : ℝ} (hk : 0 < k) (ρ : ℂ)
    (h : -Complex.I * (k:ℂ) * ⟪u.val,E⟫_ℂ = (e * Real.exp (-a*k) : ℝ) * ρ) :
    ‖E‖^2 = ‖E - ⟪u.val,E⟫_ℂ • u.val‖^2 +
      e^2 * Real.exp (-(2*a*k)) * ‖ρ‖^2 / k^2 := by
  let c := ⟪u.val,E⟫_ℂ
  have hc : c = Complex.I * ((e * Real.exp (-a*k):ℝ):ℂ) * ρ / (k:ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hk.ne')).mpr
    change ⟪u.val,E⟫_ℂ * ↑k = _
    rw [mul_assoc Complex.I, ←h]
    linear_combination (k:ℂ)*⟪u.val,E⟫_ℂ * Complex.I_mul_I
  have hu : ⟪u.val,u.val⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, u.property]; norm_num
  have ho : ⟪c • u.val,E - c • u.val⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, hu, mul_one, sub_self, mul_zero]
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [add_sub_cancel, norm_smul, u.property, mul_one] at hh
  simp only [←sq] at hh
  rw [hh, add_comm]
  congr 1
  rw [hc]
  simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
  rw [←Real.exp_nat_mul]
  norm_num
  ring_nf

open UV.SectorPlane
open scoped RealInnerProductSpace ENNReal
def complexSpatial (p : Spatial) : Polarization := WithLp.toLp 2 fun i => (p i : ℂ)

theorem complexSpatial_norm (p : Spatial) : ‖complexSpatial p‖ = ‖p‖ := by
  simp [complexSpatial,EuclideanSpace.norm_eq]

/-- Spatial Fourier modes are indexed on the actual dual torus with the
harmonic mode prescribed separately. -/
abbrev NonzeroMode := {k : OrderedHopWinding // k ≠ 0}

def spatialUnit (p : Spatial) (h : 0 < ‖p‖) : UnitVector Polarization :=
  ⟨((‖p‖⁻¹:ℝ):ℂ) • complexSpatial p, by
    simp [norm_smul,complexSpatial_norm,h.ne']⟩

/-- Actual unsmoothed finite-configuration charge density, including every
diagonal self term and every mixed term when its squared norm is taken. -/
def chargeMode {I : Type*} [Fintype I] (s : I → ℝ) (x : I → Spatial) (p : Spatial) : ℂ :=
  ∑ j, (s j:ℂ) * phase (-⟪p,x j⟫_ℝ)

theorem chargeMode_norm_le {I : Type*} [Fintype I] (s : I → ℝ) (x : I → Spatial) (p : Spatial) :
    ‖chargeMode s x p‖ ≤ ∑ j, |s j| := by
  apply (norm_sum_le _ _).trans
  simp

def modeUnit {δ : Fin 3 → ℝ} {d : ℝ} (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (k : NonzeroMode) :
    UnitVector Polarization := spatialUnit (orderedTorusMomentum δ k.val)
      (hd.trans_le (ordered_torus_gap hd hδ k.property))

/-- The full electric energy (on its natural extended nonnegative form
domain) splits exactly into the transverse energy and the Poisson-smeared
Gauss square of the finite position configuration, summed over every torus
mode except zero. -/
theorem torus_gauss_energy {I : Type*} [Fintype I] {δ : Fin 3 → ℝ} {d V : ℝ}
    (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (hV : 0<V) (e a : ℝ) (s : I → ℝ) (x : I → Spatial)
    (E : NonzeroMode → Polarization)
    (h : ∀ k : NonzeroMode, let p := orderedTorusMomentum δ k.val;
          -Complex.I * (‖p‖:ℂ) * ⟪(modeUnit hd hδ k).val,E k⟫_ℂ =
            (e * Real.exp (-a*‖p‖):ℝ) * chargeMode s x p) :
    (∑' k : NonzeroMode, ENNReal.ofReal (‖E k‖^2/(2*V))) =
      (∑' k : NonzeroMode, let u := (modeUnit hd hδ k).val;
          ENNReal.ofReal (‖E k - ⟪u,E k⟫_ℂ • u‖^2/(2*V))) +
      ∑' k : NonzeroMode, let p := orderedTorusMomentum δ k.val;
          ENNReal.ofReal (e^2 * Real.exp (-(2*a*‖p‖)) * ‖chargeMode s x p‖^2 / ‖p‖^2 / (2*V)) := by
  rw [←ENNReal.tsum_add]
  apply tsum_congr
  intro k
  let p := orderedTorusMomentum δ k.val
  have hp : 0 < ‖p‖ := hd.trans_le (ordered_torus_gap hd hδ k.property)
  have hs := maxwell_gauss_mode (modeUnit hd hδ k) (E k) e a hp (chargeMode s x p) (h k)
  rw [hs, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]

end UV.MovingGauss

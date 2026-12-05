import UV.ContinuationSectorPlane
import UV.FurtherShellBoundary
import UV.CompletionRootMagneticPhysicalFourier
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Klein–Gordon surface pairings on a fixed copy and reparametrization of
admitted scattering limits. The GT slot retains its offset, sector, and unit
carrier; the spatial volume on the Cauchy surface has no orientation sign. -/
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate Topology RealInnerProductSpace

namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E]

/-- Tangent to the embedded curve parametrized by clock-forward GT distance. -/
theorem Plane.lsz_surface_normal [InnerProductSpace ℝ E] (d : Plane E) (γ : ℝ) (x : Spatial) :
    HasDerivAt (fun t => (d.embedGTL (d.orientedGT t) x).1)
      (sectorSign d.s • (d.Ghat : E)) γ := by
  simpa [Plane.embedGTL, Plane.orientedGT] using
    ((((hasDerivAt_id γ).const_mul (sectorSign d.s)).add_const d.b_s).smul_const (d.Ghat : E))

/-- The directional derivative is taken along a unit normal in either
sector, including in an ambient space of multiple GT directions. -/
theorem Plane.lsz_ambient_normal_derivative [InnerProductSpace ℝ E] (d : Plane E) (γ : ℝ)
    (x : Spatial) (F : E → ℂ) (hF : DifferentiableAt ℝ F (d.embedGTL (d.orientedGT γ) x).1) :
    ‖sectorSign d.s • (d.Ghat : E)‖ = 1 ∧
    deriv (fun t => F (d.embedGTL (d.orientedGT t) x).1) γ =
      sectorSign d.s • fderiv ℝ F (d.embedGTL (d.orientedGT γ) x).1 (d.Ghat : E) := by
  constructor
  · simp [norm_smul, Real.norm_eq_abs, d.Ghat.property]
  · have h := hF.hasFDerivAt.comp_hasDerivAt γ (d.lsz_surface_normal γ x)
    simpa using h.deriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Weak matrix elements can be taken with `V = ℂ`; the same pairing
applies to vector-valued channel fields on an admitted smearing domain. -/
def kgSurface (f : ℝ → Spatial → ℂ) (g : ℝ → Spatial → V) (t : ℝ) : V :=
  Complex.I • ∫ x : Spatial, conj (f t x) • deriv (fun u => g u x) t -
    deriv (fun u => conj (f u x)) t • g t x

/-- Reparameterizing both fields by oriented GT yields the signed
carrier derivative exactly once. The surface measure remains spatial volume. -/
theorem Plane.lsz_kg_surface (d : Plane E) (X : ℝ) (f : ℝ → Spatial → ℂ)
    (g : ℝ → Spatial → V) :
    kgSurface (fun γ => f (d.orientedGT γ)) (fun γ => g (d.orientedGT γ)) (d.orientedGT X) =
      (sectorSign d.s : ℂ) • kgSurface f g X := by
  unfold Plane.orientedGT
  cases d.s with
  | N => simp [sectorSign]
  | A =>
    simp only [sectorSign, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    unfold kgSurface
    simp only [neg_neg]
    rw [← smul_neg, ← integral_neg]
    apply congrArg (fun v : V => Complex.I • v)
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [deriv_comp_neg (fun t => g t x) (-X), deriv_comp_neg (fun t => conj (f t x)) (-X)]
    simp [sub_eq_add_neg, add_comm]

/-- A single positive-frequency mode, with arbitrary spatial amplitude.
The explicit phase includes the full spatial momentum covector. -/
def lszMode (κ : ℝ) (p : Spatial) (u : Spatial → ℂ) (γ : ℝ) (x : Spatial) : ℂ :=
  Complex.exp (((⟪p,x⟫ - κ * γ : ℝ) : ℂ) * Complex.I) * u x

theorem lsz_mode_derivative (κ : ℝ) (p : Spatial) (u : Spatial → ℂ) (γ : ℝ) (x : Spatial) :
    HasDerivAt (fun t => lszMode κ p u t x) (-Complex.I * (κ : ℂ) * lszMode κ p u γ x) γ := by
  let θ (t : ℝ) := ⟪p,x⟫ - κ*t
  have hθ : HasDerivAt θ (-κ) γ := by
    simpa [θ] using ((hasDerivAt_id γ).const_mul κ).const_sub ⟪p,x⟫
  have h := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt γ hθ).mul_const Complex.I).cexp).mul_const (u x)
  convert h using 1
  simp [lszMode, θ]
  ring

/-- The oriented KG density on an equal-frequency pair has the
positive factor 2κ; the spatial phases cancel in either sector. -/
theorem lsz_mode_surface (κ : ℝ) (p : Spatial) (u v : Spatial → ℂ) (γ : ℝ) :
    kgSurface (lszMode κ p u) (lszMode κ p v) γ =
      (2 * (κ : ℂ)) * ∫ x : Spatial, conj (u x) * v x := by
  let phase (x : Spatial) := Complex.exp (((⟪p,x⟫ - κ*γ : ℝ) : ℂ) * Complex.I)
  have h1 (x : Spatial) : conj (phase x) * phase x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [show ‖phase x‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
    norm_num
  unfold kgSurface
  change Complex.I * _ = _
  calc
    _ = Complex.I * (∫ x : Spatial,
        (-2 * Complex.I * (κ : ℂ)) * (conj (u x) * v x)) := by
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      have hconj := (lsz_mode_derivative κ p u γ x).star
      change HasDerivAt (fun t => conj (lszMode κ p u t x))
        (conj (-Complex.I * (κ : ℂ) * lszMode κ p u γ x)) γ at hconj
      dsimp only
      rw [(lsz_mode_derivative κ p v γ x).deriv, hconj.deriv]
      change conj (phase x * u x) * (-Complex.I * (κ : ℂ) * (phase x * v x)) -
        conj (-Complex.I * (κ : ℂ) * (phase x * u x)) * (phase x * v x) = _
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      linear_combination (-2 * Complex.I * (κ : ℂ) * conj (u x) * v x) * h1 x
    _ = _ := by
      rw [integral_const_mul]
      linear_combination (-2 * (κ : ℂ) * (∫ x : Spatial, conj (u x) * v x)) * Complex.I_mul_I

/-- Carrier endpoints corresponding to physical preparation and detection. -/
def Sector.lszEndpoint (s : Sector) (outgoing : Bool) : Filter ℝ :=
  match s, outgoing with
  | .N, true | .A, false => atTop
  | .N, false | .A, true => atBot

theorem Plane.lsz_endpoint_transport (d : Plane E) (outgoing : Bool) :
    Tendsto d.orientedGT (d.s.lszEndpoint outgoing)
      (if outgoing then atTop else atBot) := by
  unfold Plane.orientedGT
  cases d.s <;> cases outgoing <;>
    simp [Sector.lszEndpoint, sectorSign, tendsto_neg_atTop_atBot, tendsto_neg_atBot_atTop] <;> exact tendsto_id

/-- With the scattering limits supplied on the physical channel, the
normalized incoming and outgoing annihilation limits are recovered on
their respective signed carrier ends. -/
theorem Plane.lsz_annihilation_limits (d : Plane E) {Z : ℝ} (hZ : 0 < Z)
    (f : ℝ → Spatial → ℂ) (g : ℝ → Spatial → V) (ain aout : V)
    (hin : Tendsto (kgSurface (fun γ => f (d.orientedGT γ)) (fun γ => g (d.orientedGT γ)))
      atBot (𝓝 ain))
    (hout : Tendsto (kgSurface (fun γ => f (d.orientedGT γ)) (fun γ => g (d.orientedGT γ)))
      atTop (𝓝 aout)) :
    0 < (Real.sqrt Z)⁻¹ ∧
    Tendsto (fun X => (((Real.sqrt Z)⁻¹ : ℝ) : ℂ) • ((sectorSign d.s : ℂ) • kgSurface f g X))
      (d.s.lszEndpoint false) (𝓝 ((((Real.sqrt Z)⁻¹ : ℝ) : ℂ) • ain)) ∧
    Tendsto (fun X => (((Real.sqrt Z)⁻¹ : ℝ) : ℂ) • ((sectorSign d.s : ℂ) • kgSurface f g X))
      (d.s.lszEndpoint true) (𝓝 ((((Real.sqrt Z)⁻¹ : ℝ) : ℂ) • aout)) := by
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hZ), ?_, ?_⟩
  · have ht := hin.comp (d.lsz_endpoint_transport false)
    exact tendsto_const_nhds.smul (ht.congr fun X => d.lsz_kg_surface X f g)
  · have ht := hout.comp (d.lsz_endpoint_transport true)
    exact tendsto_const_nhds.smul (ht.congr fun X => d.lsz_kg_surface X f g)

/-- On a common domain with the physical adjoint relation, the creation
matrix element tends to the conjugate of the annihilation matrix element on
the same carrier end. The positive residue contributes a real scalar. -/
theorem Plane.lsz_adjoint_packet_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (d : Plane E) (outgoing : Bool) (A B : ℝ → H →ₗ.[ℂ] H)
    (adj : ∀ X, (A X).IsFormalAdjoint (B X)) (u v : H)
    (hu : ∀ X, u ∈ (A X).domain) (hv : ∀ X, v ∈ (B X).domain)
    {z : ℂ} (Z : ℝ)
    (h : Tendsto (fun X => inner ℂ v (A X ⟨u,hu X⟩)) (d.s.lszEndpoint outgoing) (𝓝 z)) :
    Tendsto (fun X => ((Real.sqrt Z)⁻¹ : ℂ) * inner ℂ u (B X ⟨v,hv X⟩))
      (d.s.lszEndpoint outgoing) (𝓝 (conj (((Real.sqrt Z)⁻¹ : ℂ) * z))) := by
  have h' := (Complex.continuous_conj.continuousAt.tendsto.comp h).const_mul ((Real.sqrt Z)⁻¹ : ℂ)
  rw [map_mul, map_inv₀, Complex.conj_ofReal]
  refine h'.congr fun X => ?_
  dsimp only [Function.comp_apply]
  rw [inner_conj_symm]
  exact congrArg _ (adj X ⟨u,hu X⟩ ⟨v,hv X⟩)

section Packets

open UV.RootMagneticPhysicalFourier

/-- Admitted spatial L² Cauchy traces reproduce the pointwise KG
surface integral. The derivative of the test packet is conjugated. -/
theorem kg_surface_cauchy_inner (t : ℝ) (f g : ℝ → Spatial → ℂ)
    (F G dF dG : Lp ℂ 2 (volume : Measure Spatial))
    (hf : ∀ᵐ x, f t x = F x) (hg : ∀ᵐ x, g t x = G x)
    (hdf : ∀ᵐ x, deriv (fun u => conj (f u x)) t = conj (dF x))
    (hdg : ∀ᵐ x, deriv (fun u => g u x) t = dG x) :
    kgSurface f g t = Complex.I * (inner ℂ F dG - inner ℂ dF G) := by
  rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner F dG) (L2.integrable_inner dF G)]
  unfold kgSurface
  change Complex.I * _ = _
  congr 1
  apply integral_congr_ae
  filter_upwards [hf,hg,hdf,hdg] with x hx hy hu hv
  simp only [hx,hy,hu,hv, RCLike.inner_apply, smul_eq_mul]
  ring

private theorem packet_density (κ : ℝ) (z a b : ℂ) (hz : conj z * z = 1) :
    let f := z*a / (2*(κ:ℂ))
    let g := z*b / (2*(κ:ℂ))
    Complex.I * (conj f * (-Complex.I*(κ:ℂ)*g) - conj (-Complex.I*(κ:ℂ)*f)*g) =
      conj a * b / (2*(κ:ℂ)) := by
  dsimp only
  by_cases hk : κ = 0
  · simp [hk]
  · have hk' : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg]
    field_simp
    linear_combination (-2 * conj a * b * conj z * z) * Complex.I_mul_I + (2 * conj a * b) * hz

/-- In the physical inverse Fourier representation a covariantly normalized
positive-frequency packet has Cauchy coefficient exp(-iκt)A/(2κ) and
derivative coefficient -iκ times that coefficient. Plancherel gives exactly
the positive sheet measure dp/[(2π)³ 2κ] for the KG pairing of any two
packets with these admitted L² traces. -/
theorem lsz_covariant_packet_pairing (t m : ℝ) (A B : Spatial → ℂ)
    (F G dF dG : Lp ℂ 2 (volume : Measure Spatial))
    (hF : ∀ᵐ p ∂physicalMomentumMeasure Spatial, physicalFourier F p =
      Complex.exp (((-shellFrequency m p*t : ℝ) : ℂ) * Complex.I) * A p /
        (2*(shellFrequency m p:ℂ)))
    (hG : ∀ᵐ p ∂physicalMomentumMeasure Spatial, physicalFourier G p =
      Complex.exp (((-shellFrequency m p*t : ℝ) : ℂ) * Complex.I) * B p /
        (2*(shellFrequency m p:ℂ)))
    (hF' : ∀ᵐ p ∂physicalMomentumMeasure Spatial, physicalFourier dF p =
      -Complex.I * (shellFrequency m p : ℂ) * physicalFourier F p)
    (hG' : ∀ᵐ p ∂physicalMomentumMeasure Spatial, physicalFourier dG p =
      -Complex.I * (shellFrequency m p : ℂ) * physicalFourier G p) :
    Complex.I * (inner ℂ F dG - inner ℂ dF G) =
      ∫ p, conj (A p) * B p / (2*(shellFrequency m p:ℂ)) ∂physicalMomentumMeasure Spatial := by
  rw [← physicalFourier.inner_map_map F dG, ← physicalFourier.inner_map_map dF G,
    L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hF,hG,hF',hG'] with p hf hg hf' hg'
  simp only [RCLike.inner_apply]
  rw [hf', hg', hf, hg, mul_comm (_ * _ * _) (conj _), mul_comm _ (conj (_ * _ * _))]
  apply packet_density
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

end Packets
end UV.SectorPlane

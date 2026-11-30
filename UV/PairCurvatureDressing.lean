import UV.PairCurvatureVacuum
import Mathlib.Analysis.Matrix.Order
import UV.ContinueOrderedCurrentRootGauge

/-! Opposite Coulomb endpoint phases before differentiating the neutral
pair source. Spatial positions and momenta use the fixed carrier chart. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped RealInnerProductSpace Topology
namespace UV.PairCurvature.Dressing

/-- Longitudinal primitive on the real Fourier probe
B cos(P·x)+C sin(P·x). Constant gauge modes are fixed to zero. -/
def primitive (P B C x : ChargeSpatialMomentum) : ℝ :=
  (⟪P,B⟫*Real.sin ⟪P,x⟫-⟪P,C⟫*Real.cos ⟪P,x⟫)/‖P‖^2

theorem primitive_direction (P B C x v : ChargeSpatialMomentum) :
    HasDerivAt (fun t : ℝ => primitive P B C (x+t • v))
      ((⟪P,B⟫*Real.cos ⟪P,x⟫+⟪P,C⟫*Real.sin ⟪P,x⟫)*⟪P,v⟫/‖P‖^2) 0 := by
  let b := ⟪P,x⟫
  let d := ⟪P,v⟫
  have line : HasDerivAt (fun t : ℝ => b+t*d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const d).const_add b
  have h := (((line.sin).const_mul ⟪P,B⟫).sub ((line.cos).const_mul ⟪P,C⟫)).div_const (‖P‖^2)
  convert h using 1
  · funext t
    simp [primitive,b,d,inner_add_right,real_inner_smul_right]
  · dsimp [b,d]; ring

/-- Gauge parameter a cos(P·x)+b sin(P·x) adds its own primitive. The
conjugate charge phases below therefore cancel its two endpoint variations. -/
theorem primitive_gauge (P B C x : ChargeSpatialMomentum) (hP : P ≠ 0) (a b : ℝ) :
    primitive P (B+b • P) (C-a • P) x=primitive P B C x+
      (a*Real.cos ⟪P,x⟫+b*Real.sin ⟪P,x⟫) := by
  have hp := norm_ne_zero_iff.mpr hP
  simp only [primitive,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem primitive_transverse (P B C : ChargeSpatialMomentum) (hB : ⟪P,B⟫=0) (hC : ⟪P,C⟫=0) (x) :
    primitive P B C x=0 := by simp [primitive,hB,hC]

theorem primitive_bound (P B C x : ChargeSpatialMomentum) :
    |primitive P B C x| ≤ (|⟪P,B⟫|+|⟪P,C⟫|)/‖P‖^2 := by
  rw [primitive,abs_div,abs_of_nonneg (sq_nonneg ‖P‖)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (abs_sub _ _).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

/-- The real phase generator for a positive particle at x and a hole at y
has the opposite sign to their gauge transformation. -/
def phaseGenerator {X : Type*} (χ : X → ℝ) (e : ℝ) (z : X × X) : ℝ := e*(χ z.2-χ z.1)

def endpointPhase {X : Type*} (χ : X → ℝ) (e : ℝ) (z : X × X) : ℂ :=
  Complex.exp (Complex.I*(phaseGenerator χ e z:ℂ))

theorem opposite_endpoint_phases {X : Type*} (χ : X → ℝ) (e : ℝ) (z : X × X) :
    endpointPhase χ e z=Complex.exp (-Complex.I*(e:ℂ)*(χ z.1:ℂ))*Complex.exp (Complex.I*(e:ℂ)*(χ z.2:ℂ)) := by
  rw [←Complex.exp_add]
  unfold endpointPhase phaseGenerator
  congr 1; push_cast; ring

theorem endpoint_gauge_cancellation {X : Type*} (χ ξ : X → ℝ) (e : ℝ) (z : X × X) :
    endpointPhase (fun x => χ x+ξ x) e z *
      (Complex.exp (Complex.I*(e:ℂ)*(ξ z.1:ℂ))*Complex.exp (-Complex.I*(e:ℂ)*(ξ z.2:ℂ)))=
        endpointPhase χ e z := by
  rw [endpointPhase,endpointPhase,←Complex.exp_add,←Complex.exp_add]
  congr 1
  unfold phaseGenerator
  push_cast
  ring

/-- Packet matrix element with its background endpoint generator. The
integrable packet density can include two L² wave functions. -/
def phasePacket {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (F : Z → ℂ) (g : Z → ℝ) (a : ℝ) : ℂ :=
  ∫ z, F z*Complex.exp (Complex.I*(a:ℂ)*(g z:ℂ)) ∂μ

private theorem phase_norm (a g : ℝ) : ‖Complex.exp (Complex.I*(a:ℂ)*(g:ℂ))‖=1 := by
  simp [Complex.norm_exp,Complex.mul_re]

private theorem packet_integrable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℂ}
    (hF : Integrable F μ) {g : Z → ℝ} (hgm : Measurable g) (a : ℝ) :
    Integrable (fun z => F z*Complex.exp (Complex.I*(a:ℂ)*(g z:ℂ))) μ := by
  apply hF.norm.mono' (hF.aestronglyMeasurable.mul (by fun_prop : Measurable (fun z => Complex.exp (Complex.I*(a:ℂ)*(g z:ℂ)))).aestronglyMeasurable)
  refine ae_of_all _ fun z => ?_
  change ‖F z*Complex.exp (Complex.I*(a:ℂ)*(g z:ℂ))‖≤‖F z‖
  rw [norm_mul,phase_norm,mul_one]

theorem phase_packet_derivative {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℂ}
    (hF : Integrable F μ) {g : Z → ℝ} (hgm : Measurable g) {M : ℝ} (hg : ∀ z, |g z|≤M) (a : ℝ) :
    HasDerivAt (phasePacket μ F g)
      (∫ z, F z*(Complex.I*(g z:ℂ))*Complex.exp (Complex.I*(a:ℂ)*(g z:ℂ)) ∂μ) a := by
  let V (x : ℝ) (z : Z) := F z*Complex.exp (Complex.I*(x:ℂ)*(g z:ℂ))
  let W (x : ℝ) (z : Z) := F z*(Complex.I*(g z:ℂ))*Complex.exp (Complex.I*(x:ℂ)*(g z:ℂ))
  have hm (x) : AEStronglyMeasurable (W x) μ := by
    apply (hF.aestronglyMeasurable.mul (measurable_const.mul (Complex.measurable_ofReal.comp hgm)).aestronglyMeasurable).mul
    exact (by fun_prop : Measurable (fun z => Complex.exp (Complex.I*(x:ℂ)*(g z:ℂ)))).aestronglyMeasurable
  have hw (x z) : ‖W x z‖≤M*‖F z‖ := by
    simp only [W,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,phase_norm,mul_one]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hg z) (norm_nonneg (F z))
  have hd (x z) : HasDerivAt (fun a => V a z) (W x z) x := by
    have h := ((((hasDerivAt_id (x:ℂ)).const_mul Complex.I).mul_const (g z:ℂ)).cexp.const_mul (F z)).comp_ofReal
    convert h using 1
    dsimp [V,W]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=V) (F':=W) (x₀:=a) (ε:=1) zero_lt_one
    (Eventually.of_forall fun x => (packet_integrable hF hgm x).aestronglyMeasurable)
    (packet_integrable hF hgm a) (hm a) (ae_of_all _ fun z x _ => hw x z)
    (hF.norm.const_mul M) (ae_of_all _ fun z x _ => hd x z)).2

private theorem generator_integrable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℂ}
    (hF : Integrable F μ) {g : Z → ℝ} (hgm : Measurable g) {M : ℝ} (hg : ∀ z, |g z|≤M) :
    Integrable (fun z => F z*(Complex.I*(g z:ℂ))) μ := by
  refine (hF.norm.mul_const M).mono' (hF.aestronglyMeasurable.mul (measurable_const.mul (Complex.measurable_ofReal.comp hgm)).aestronglyMeasurable) <| ae_of_all _ (fun z => ?_)
  change ‖F z*(Complex.I*(g z:ℂ))‖≤‖F z‖*M
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _)

/-- An Abelian field-strength component is exactly linear in the two probe
amplitudes. Its charged kernel simultaneously carries both endpoint dressings. -/
def curvaturePacket {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (F : Z → ℂ)
    (g h : Z → ℝ) (X Y : ℂ) (a b : ℝ) : ℂ :=
  ((a:ℂ)*X+(b:ℂ)*Y)*phasePacket μ (fun z => F z*Complex.exp (Complex.I*(b:ℂ)*(h z:ℂ))) g a

private theorem packet_zero {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (F : Z → ℂ) (g : Z → ℝ) :
    phasePacket μ F g 0=∫ z, F z ∂μ := by simp [phasePacket]

private theorem first_at_second {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℂ}
    (hF : Integrable F μ) {g h : Z → ℝ} (hgm : Measurable g) (hhm : Measurable h) {M : ℝ}
    (hg : ∀ z, |g z|≤M) (X Y : ℂ) (b : ℝ) :
    HasDerivAt (fun a => curvaturePacket μ F g h X Y a b)
      (X*phasePacket μ F h b + ((b:ℂ)*Y)*phasePacket μ (fun z => F z*(Complex.I*(g z:ℂ))) h b) 0 := by
  let B := fun z => F z*Complex.exp (Complex.I*(b:ℂ)*(h z:ℂ))
  have H := phase_packet_derivative (packet_integrable hF hhm b) hgm hg 0
  have coeff : HasDerivAt (fun a : ℝ => (a:ℂ)*X+(b:ℂ)*Y) X 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).mul_const X).add_const ((b:ℂ)*Y)).comp_ofReal
  change HasDerivAt (fun a : ℝ => ((a:ℂ)*X+(b:ℂ)*Y)*phasePacket μ B g a) _ _
  apply (coeff.mul H).congr_deriv
  simp only [packet_zero,Complex.ofReal_zero,zero_mul,zero_add,Complex.exp_zero,
    mul_zero,mul_one]
  dsimp only [B,phasePacket]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun z => by ring

/-- The first derivative uses the undressed kernel; the mixed derivative
has precisely the two pair contacts in which one derivative hits an endpoint
phase. These are ordinary packet derivatives with an integrable majorant. -/
theorem mixed_packet_variation {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℂ}
    (hF : Integrable F μ) {g h : Z → ℝ} (hgm : Measurable g) (hhm : Measurable h) {M N : ℝ}
    (hg : ∀ z, |g z|≤M) (hh : ∀ z, |h z|≤N) (X Y : ℂ) :
    HasDerivAt (fun a => curvaturePacket μ F g h X Y a 0) (X*(∫ z, F z ∂μ)) 0 ∧
    HasDerivAt (fun b => deriv (fun a => curvaturePacket μ F g h X Y a b) 0)
      (X*(∫ z, F z*(Complex.I*(h z:ℂ)) ∂μ)+Y*(∫ z, F z*(Complex.I*(g z:ℂ)) ∂μ)) 0 := by
  constructor
  · simpa only [packet_zero,Complex.ofReal_zero,zero_mul,add_zero] using first_at_second hF hgm hhm hg X Y 0
  · have first := (phase_packet_derivative hF hhm hh 0).const_mul X
    have second := phase_packet_derivative (generator_integrable hF hgm hg) hhm hh 0
    have coeff : HasDerivAt (fun b : ℝ => (b:ℂ)*Y) Y 0 := by simpa using ((hasDerivAt_id (0:ℂ)).mul_const Y).comp_ofReal
    have dv : (fun b => deriv (fun a => curvaturePacket μ F g h X Y a b) 0)=
        fun b => X*phasePacket μ F h b + ((b:ℂ)*Y)*phasePacket μ (fun z => F z*(Complex.I*(g z:ℂ))) h b :=
      funext fun b => (first_at_second hF hgm hhm hg X Y b).deriv
    rw [dv]
    simpa only [Complex.ofReal_zero,zero_mul,mul_zero,Complex.exp_zero,mul_one,add_zero,
      packet_zero,smul_eq_mul] using first.add (coeff.mul second)

/-- Each specified invariant-mass pair kernel is integrable in the original
relative momentum at fixed total momentum. One positive part of the same
Gaussian controls the L² pair wave and the other the Fourier integral. -/
theorem curvature_kernel_L1 {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : ChargeSpatialMomentum)
    (i j a b : Fin 4) : Integrable (fun k => physicalPairTensor m ℓ P k i j a b) := by
  let L := ℓ/2
  let s := invariantMassSq m P
  let δ := ℓ^4-L^4
  let g (k : ChargeSpatialMomentum) := Real.exp (-(δ*(s k)^2))
  have hL : 0<L := half_pos hℓ
  have mono : L^4≤δ := by dsimp [δ,L]; nlinarith [pow_nonneg hℓ.le 4]
  have gc : Continuous g := Real.continuous_exp.comp ((continuous_const.mul ((continuous_invariantMassSq m P).pow 2)).neg)
  have gi : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq gc.aestronglyMeasurable).mpr
    apply (relative_invariant_gaussian_integrable hm hL (d:=0) le_rfl P).mono' ((gc.pow 2).aestronglyMeasurable)
    refine ae_of_all _ fun k => ?_
    change ‖g k^2‖≤(1+‖k‖^(0:ℝ))*Real.exp (-(2*L^4)*(s k)^2)
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.rpow_zero,show g k^2=Real.exp (-(2*δ)*(s k)^2) by
      rw [sq,←Real.exp_add]; congr 1; ring]
    have h : Real.exp (-(2*δ)*(s k)^2)≤Real.exp (-(2*L^4)*(s k)^2) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr mono) (sq_nonneg (s k))])
    linarith [Real.exp_pos (-(2*L^4)*(s k)^2)]
  let u := Vacuum.pairWave m L P i j
  have ui : MemLp u 2 volume := Vacuum.physical_pair_wave_memLp hm hL P i j
  have em : AEStronglyMeasurable (fun k => u k (a,b)) volume :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 × Fin 4 => ℂ) (a,b)).comp_aestronglyMeasurable ui.aestronglyMeasurable
  have fac (k) : physicalPairTensor m ℓ P k i j a b=(g k:ℂ)*u k (a,b) := by
    have e : Real.exp (-(ℓ^4)*(s k)^2)=g k*Real.exp (-(L^4)*(s k)^2) := by
      dsimp [g,δ]; rw [←Real.exp_add]; congr 1; ring
    change (-Complex.I*(Real.exp (-(ℓ^4)*(s k)^2):ℂ))*_=(g k:ℂ)*((-Complex.I*(Real.exp (-(L^4)*(s k)^2):ℂ))*_)
    rw [e,Complex.ofReal_mul]; ring
  simp_rw [fac]
  apply (gi.norm.integrable_mul ui.norm).mono' ((Complex.continuous_ofReal.comp gc).aestronglyMeasurable.mul em)
  refine ae_of_all _ fun k => ?_
  change ‖(g k:ℂ)*u k (a,b)‖≤‖g k‖*‖u k‖
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u k) (a,b)) (norm_nonneg _)

abbrev Spatial := ChargeSpatialMomentum
abbrev PacketPoint := Spatial × (Spatial × Spatial)

/-- Two spatial endpoint probes of the equal-time pair kernel, in its
angular-frequency Fourier convention. Their separate charges have momenta
k and P-k. Overall Fourier normalization is retained. -/
def packetDensity (m ℓ : ℝ) (P : Spatial) (ν μ a b : Fin 4) (u v : Spatial → ℂ) (z : PacketPoint) : ℂ :=
  ((2*Real.pi:ℂ)^3)⁻¹ * (physicalPairTensor m ℓ P z.1 ν μ a b)*
    (u z.2.1*v z.2.2) * Complex.exp (Complex.I*((⟪z.1,z.2.1⟫+⟪P-z.1,z.2.2⟫:ℝ):ℂ))

theorem packetDensity_integrable {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (i j a b : Fin 4)
    {u v : Spatial → ℂ} (hu : Integrable u) (hv : Integrable v) : Integrable (packetDensity m ℓ P i j a b u v) := by
  let w := fun k => physicalPairTensor m ℓ P k i j a b
  have hw : Integrable w := curvature_kernel_L1 hm hℓ P i j a b
  let A (z : PacketPoint) := ((2*Real.pi:ℂ)^3)⁻¹*w z.1*(u z.2.1*v z.2.2)
  have ha : Integrable A := (hw.const_mul _).mul_prod (hu.mul_prod hv)
  let e (z : PacketPoint) := ⟪z.1,z.2.1⟫+⟪P-z.1,z.2.2⟫
  have ec : Continuous e := by unfold e; fun_prop
  have H := packet_integrable ha ec.measurable 1
  simpa only [packetDensity,A,w,e,Complex.ofReal_one,mul_one] using H

/-- Two endpoints of the same physical connection sampled on one Fourier
probe. The zero spatial mode is fixed by the Coulomb convention. -/
def sourceGenerator (P B C : Spatial) (e : ℝ) (z : PacketPoint) :=
  phaseGenerator (primitive P B C) e z.2

private theorem sourceGenerator_control (P B C : Spatial) (e : ℝ) :
    Measurable (sourceGenerator P B C e) ∧ ∃ M : ℝ, ∀ z, |sourceGenerator P B C e z|≤M := by
  refine ⟨?_,⟨|e| *(2*((|⟪P,B⟫|+|⟪P,C⟫|)/‖P‖^2)),?_⟩⟩
  · unfold sourceGenerator phaseGenerator primitive; fun_prop
  · intro z
    unfold sourceGenerator phaseGenerator
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    linarith [primitive_bound P B C z.2.1,primitive_bound P B C z.2.2]

/-- The actual equal-time pair kernel, the two marked field-strength
components including their coupling, and the oppositely charged Coulomb
endpoint factors, all before any differentiation on spatial packets. -/
def sourceMatrix (m ℓ : ℝ) (P : Spatial) (ν μ : Fin 4) (u v : Spatial → ℂ)
    (g h : PacketPoint → ℝ) (X Y : ℂ) (α β : ℝ) : DiracMatrix := fun a b =>
  curvaturePacket volume (packetDensity m ℓ P ν μ a b u v) g h X Y α β

/-- Weak first and mixed variations of the specified source, with an
arbitrary background one-body kinetic sector in the same spin packet
coordinates. The contact may be nonzero between vacuum and pair. Its
vacuum–vacuum coefficient vanishes identically, including all Coulomb
dressings. The result holds for integrable smooth probes and more generally
for any integrable endpoint probes. -/
theorem physical_source_variations {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P p q B C D E : Spatial)
    (e : ℝ) (ν μ a b : Fin 4) {u v : Spatial → ℂ} (hu : Integrable u) (hv : Integrable v)
    (X Y : ℂ) (kin : ℝ → ℝ → Matrix Vacuum.Slot Vacuum.Slot ℂ) :
    let g := sourceGenerator p B C e
    let h := sourceGenerator q D E e
    let F := packetDensity m ℓ P ν μ a b u v
    let O := fun α β => Vacuum.kinetic (kin α β) + Vacuum.pair (sourceMatrix m ℓ P ν μ u v g h X Y α β)
    (∀ α β, FermionWick.vacuum (O α β 1)=0) ∧
    HasDerivAt (fun α => Vacuum.readPair a b (O α 0 1)) (X*(∫ z, F z)) 0 ∧
    HasDerivAt (fun β => deriv (fun α => Vacuum.readPair a b (O α β 1)) 0)
      (X*(∫ z, F z*(Complex.I*(h z:ℂ)))+Y*(∫ z, F z*(Complex.I*(g z:ℂ)))) 0 := by
  intro g h F O
  obtain ⟨gm,M,hg⟩ := sourceGenerator_control p B C e
  obtain ⟨hm',N,hh⟩ := sourceGenerator_control q D E e
  refine ⟨?_,?_⟩
  · exact fun α β => Vacuum.source_vacuum_zero _ _
  · simp only [O,Vacuum.pair_source_matrix,sourceMatrix]
    exact mixed_packet_variation (packetDensity_integrable hm hℓ P ν μ a b hu hv) gm hm' hg hh X Y

private def spatialPart (w : DiracMomentum) : Spatial := WithLp.toLp 2 (fun j : Fin 3 => w j.succ)

/-- The same real plane-wave connection furnishes the longitudinal primitive
and exterior derivative. The fixed phase allows both real Fourier quadratures. -/
def photonPrimitive (Q : DiracMomentum) (u : SectorPlane.UnitVector DiracMomentum) (θ : ℝ) : Spatial → ℝ :=
  primitive (spatialPart Q) (Real.sin θ • spatialPart u.val) (Real.cos θ • spatialPart u.val)

def photonStrength (Q : DiracMomentum) (u : SectorPlane.UnitVector DiracMomentum) (θ e : ℝ)
    (ν μ : Fin 4) : ℂ := ((-e/2*Real.cos θ*(Q ν*u.val μ-Q μ*u.val ν):ℝ):ℂ)

private def photonField (Q : DiracMomentum) (u : SectorPlane.UnitVector DiracMomentum) (θ : ℝ)
    (x : DiracMomentum) (j : Fin 4) := u.val j*Real.sin (θ+⟪Q,x⟫)

private theorem photon_component_derivative (Q : DiracMomentum) (u : SectorPlane.UnitVector DiracMomentum)
    (θ : ℝ) (ν μ : Fin 4) :
    HasDerivAt (fun t : ℝ => photonField Q u θ (t • (osAxis ν).val) μ) (u.val μ*(Real.cos θ*Q ν)) 0 := by
  have axis : ⟪Q,(osAxis ν).val⟫=Q ν := by simp [osAxis,EuclideanSpace.inner_single_right]
  have h := ((((hasDerivAt_id (0:ℝ)).mul_const (Q ν)).const_add θ).sin).const_mul (u.val μ)
  simpa only [photonField,real_inner_smul_right,axis,id_eq,one_mul,zero_mul,add_zero] using h

theorem photon_field_strength (Q : DiracMomentum) (u : SectorPlane.UnitVector DiracMomentum)
    (θ e : ℝ) (ν μ : Fin 4) :
    photonStrength Q u θ e ν μ = ((-e/2*(deriv (fun t : ℝ => photonField Q u θ (t • (osAxis ν).val) μ) 0 -
      deriv (fun t : ℝ => photonField Q u θ (t • (osAxis μ).val) ν) 0):ℝ):ℂ) := by
  rw [(photon_component_derivative ..).deriv,(photon_component_derivative ..).deriv]
  unfold photonStrength; congr 1; ring

private theorem photon_spatial_phase (Q : DiracMomentum) (x : Spatial) :
    ⟪Q,massiveCarrier 0 x⟫=⟪spatialPart Q,x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,star_trivial]
  simp [dotProduct,Fin.sum_univ_succ,spatialPart,massiveCarrier]

/-- At each real probe the Coulomb primitive comes from that probe's actual
spatial field; the derivative is its longitudinal projection. -/
theorem photon_primitive_from_connection (Q : DiracMomentum) (u : SectorPlane.UnitVector DiracMomentum)
    (θ : ℝ) (x v : Spatial) :
    HasDerivAt (fun t : ℝ => photonPrimitive Q u θ (x+t • v))
      (⟪spatialPart Q,WithLp.toLp 2 (fun j : Fin 3 => photonField Q u θ (massiveCarrier 0 x) j.succ)⟫*
        ⟪spatialPart Q,v⟫/‖spatialPart Q‖^2) 0 := by
  have eq : WithLp.toLp 2 (fun j : Fin 3 => photonField Q u θ (massiveCarrier 0 x) j.succ)=
      (Real.sin (θ+⟪spatialPart Q,x⟫)) • spatialPart u.val := by
    ext j
    change u.val j.succ*Real.sin (θ+⟪Q,massiveCarrier 0 x⟫)=Real.sin _*u.val j.succ
    rw [photon_spatial_phase]; ring
  rw [eq,real_inner_smul_right]
  apply (primitive_direction (spatialPart Q) (Real.sin θ • spatialPart u.val) (Real.cos θ • spatialPart u.val) x v).congr_deriv
  rw [real_inner_smul_right,real_inner_smul_right,Real.sin_add]; ring

/-- The actual two external probes, their electric coupling, both transported
endpoints, the charge kernel and the selected spin slots enter one packet
response. At zero background the derivative is the undressed pair vertex
with the differentiated field strength. The only mixed dressing insertion
is itself a pair operator and has zero vacuum expectation. -/
theorem same_connection_packet_variations {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial)
    (Q R : DiracMomentum) (u v : SectorPlane.UnitVector DiracMomentum) (θ φ e : ℝ) (ν μ a b : Fin 4)
    {f l : Spatial → ℂ} (hf : Integrable f) (hl : Integrable l) (kin : ℝ → ℝ → Matrix Vacuum.Slot Vacuum.Slot ℂ) :
    let g := fun z : PacketPoint => phaseGenerator (photonPrimitive Q u θ) e z.2
    let h := fun z : PacketPoint => phaseGenerator (photonPrimitive R v φ) e z.2
    let X := photonStrength Q u θ e ν μ
    let Y := photonStrength R v φ e ν μ
    let F := packetDensity m ℓ P ν μ a b f l
    let O := fun α β => Vacuum.kinetic (kin α β)+Vacuum.pair (sourceMatrix m ℓ P ν μ f l g h X Y α β)
    (∀ α β, FermionWick.vacuum (O α β 1)=0) ∧
    HasDerivAt (fun α => Vacuum.readPair a b (O α 0 1)) (X*∫ z, F z) 0 ∧
    HasDerivAt (fun β => deriv (fun α => Vacuum.readPair a b (O α β 1)) 0)
      (X*(∫ z, F z*(Complex.I*(h z:ℂ)))+Y*(∫ z, F z*(Complex.I*(g z:ℂ)))) 0 :=
  physical_source_variations hm hℓ P (spatialPart Q) (spatialPart R)
    (Real.sin θ • spatialPart u.val) (Real.cos θ • spatialPart u.val)
    (Real.sin φ • spatialPart v.val) (Real.cos φ • spatialPart v.val) e ν μ a b hf hl _ _ kin

/-- Exhausting the physical momenta of both particles and the relative time
in the same cutoff reproduces the original continuum vacuum coefficient. -/
theorem simultaneous_cutoff_limit {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (ω : ℝ) (P : Spatial) (i j l h : Fin 4)
    (H J C : Spatial → Matrix Vacuum.Slot Vacuum.Slot ℂ) (D : Spatial → DiracMatrix) :
    let μ := (volume : Measure Spatial).prod (volume.restrict (Set.Ioi (0:ℝ)))
    let S := fun n : ℕ => {z : Spatial × ℝ | max ‖z.1‖ (max ‖P-z.1‖ |z.2|)≤n}
    Tendsto (fun n => ∫ z in S n, Vacuum.physicalTime m ℓ ω P i j l h H J C D z ∂μ) atTop
      (𝓝 (∫ k, rawTransfer m ℓ ω P k i j l h)) := by
  intro μ S
  let F := Vacuum.physicalTime m ℓ ω P i j l h H J C D
  obtain ⟨hint,eq⟩ := Vacuum.physical_ordered_joint hm hℓ ω P i j l h H J C D
  have hM (n : ℕ) : MeasurableSet (S n) := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have inc : Monotone S := by
    intro a b hab z hz
    change max ‖z.1‖ (max ‖P-z.1‖ |z.2|)≤(a:ℝ) at hz
    exact hz.trans (Nat.cast_le.mpr hab : (a:ℝ)≤(b:ℝ))
  have cover : (⋃ n, S n)=Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n,hn⟩ := exists_nat_ge (max ‖z.1‖ (max ‖P-z.1‖ |z.2|))
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  rw [←eq]
  simpa only [cover,Measure.restrict_univ] using tendsto_setIntegral_of_monotone hM inc hint.integrableOn

section MagneticKinetic

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Magnetic Gram form on an arbitrary finite basis of spatial orbitals.
The background can transfer momentum between any two orbitals. -/
def magneticGram (m e : ℝ) (p A : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (m^2:ℝ) • 1+∑ j, (p j-(e:ℂ) • A j)ᴴ*(p j-(e:ℂ) • A j)

private theorem magneticGram_nonneg (m e : ℝ) (p A : Fin 3 → Matrix ι ι ℂ) : 0 ≤ magneticGram m e p A := by
  exact add_nonneg (smul_nonneg (sq_nonneg _) zero_le_one) (Finset.sum_nonneg (fun j _ => star_mul_self_nonneg _))

def magneticKinetic (m e : ℝ) (p A : Fin 3 → Matrix ι ι ℂ) := CFC.sqrt (magneticGram m e p A)

theorem magnetic_kinetic_square (m e : ℝ) (p A : Fin 3 → Matrix ι ι ℂ) :
    0≤magneticKinetic m e p A ∧ magneticKinetic m e p A*magneticKinetic m e p A=magneticGram m e p A := by
  have h := magneticGram_nonneg m e p A
  exact ⟨CFC.sqrt_nonneg _,CFC.sqrt_mul_sqrt_self _⟩

/-- Actual one-particle magnetic transfer. The sign of e selects particle
or hole. The unit vacuum of its second quantization is fixed at every
background, including mode-changing magnetic probes. -/
def magneticTransfer (m e t : ℝ) (p A : Fin 3 → Matrix ι ι ℂ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  Matrix.toLin' (NormedSpace.exp ℂ ((-t:ℝ) • magneticKinetic m e p A))

theorem magnetic_square_root_vacuum (m e t : ℝ) (p A B : Fin 3 → Matrix ι ι ℂ)
    (G : Module.End ℂ (FermionWick.Fock (ι → ℂ))) :
    let U := magneticTransfer m e t p A
    let V := magneticTransfer m e t p B
    let Δ := (ExteriorAlgebra.map U).toLinearMap-(ExteriorAlgebra.map V).toLinearMap
    FermionWick.vacuum (G (Δ 1))=0 ∧ ∀ z, FermionWick.vacuum (Δ (G z))=0 :=
  Vacuum.kinetic_transfer_variation _ _ G

end MagneticKinetic

end UV.PairCurvature.Dressing

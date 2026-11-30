import UV.ThermalPairInteractionStanding
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-! The magnetic standing readout as the spatial curl of its transverse
potential on the physical covering space of a cubic torus. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real UV.SectorPlane MeasureTheory Matrix
open scoped RealInnerProductSpace ComplexConjugate

private def cross (u v : ChargeSpatialMomentum) : ChargeSpatialMomentum :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

private theorem inner_dot (u v : ChargeSpatialMomentum) :
    inner ℝ u v = (WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]

/-- The inverse right-angle polarization rotation for the magnetic curl. -/
def potentialPolarization (q : ChargeSpatialMomentum) (hq : 0<‖q‖)
    (e : UnitVector ChargeSpatialMomentum) (he : inner ℝ q e.val = 0) :
    UnitVector ChargeSpatialMomentum :=
  ⟨‖q‖⁻¹ • cross e.val q,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    have eh : inner ℝ e.val q=0 := (real_inner_comm ..).trans he
    simp [cross,InnerProductGeometry.norm_ofLp_crossProduct,
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp eh,
      e.property,hq.ne']⟩

theorem potential_polarization_geometry (q : ChargeSpatialMomentum) (hq : 0<‖q‖)
    (e : UnitVector ChargeSpatialMomentum) (he : inner ℝ q e.val=0) :
    let p := (potentialPolarization q hq e he).val
    inner ℝ q p=0 ∧ inner ℝ e.val p=0 ∧ cross q p=‖q‖ • e.val := by
  intro p
  change inner ℝ q (‖q‖⁻¹ • cross e.val q)=0 ∧ inner ℝ e.val (‖q‖⁻¹ • cross e.val q)=0 ∧ _
  refine ⟨by rw [real_inner_smul_right,inner_dot]; simp [cross],by rw [real_inner_smul_right,inner_dot]; simp [cross],?_⟩
  have hqe := (inner_dot e.val q).symm.trans ((real_inner_comm ..).trans he)
  have hqq := (inner_dot q q).symm.trans (real_inner_self_eq_norm_sq q)
  apply (WithLp.toLp_injective 2).eq_iff.mp
  change WithLp.toLp 2 (crossProduct (WithLp.ofLp q) (‖q‖⁻¹ • (crossProduct (WithLp.ofLp e.val) (WithLp.ofLp q)))) =
    WithLp.toLp 2 (‖q‖ • WithLp.ofLp e.val)
  rw [map_smul,cross_cross_eq_smul_sub_smul',hqe,hqq,zero_smul,sub_zero,smul_smul]
  simp [sq,hq.ne']

/-- A standing profile and its quarter-period partner on a real phase. -/
def magneticPhase (a : ℂ) (θ : ℝ) : ℝ := 2*(a.re*cos θ-a.im*sin θ)
def potentialPhase (a : ℂ) (θ : ℝ) : ℝ := 2*(a.re*sin θ+a.im*cos θ)

private theorem dpotential (a : ℂ) (θ : ℝ) :
    HasDerivAt (potentialPhase a) (magneticPhase a θ) θ := by
  simpa only [potentialPhase,magneticPhase,mul_neg,sub_eq_add_neg] using
    (((Real.hasDerivAt_sin θ).const_mul a.re).add ((Real.hasDerivAt_cos θ).const_mul a.im)).const_mul 2

private theorem dmagnetic (a : ℂ) (θ : ℝ) :
    HasDerivAt (magneticPhase a) (-potentialPhase a θ) θ := by
  convert (((Real.hasDerivAt_cos θ).const_mul a.re).sub ((Real.hasDerivAt_sin θ).const_mul a.im)).const_mul 2 using 1
  dsimp [potentialPhase]
  ring

def standingPotential (q : ChargeSpatialMomentum) (hq : 0<‖q‖)
    (e : UnitVector ChargeSpatialMomentum) (he : inner ℝ q e.val=0) (V : ℝ) (a : ℂ)
    (x : ChargeSpatialMomentum) (c : Fin 3) : ℝ :=
  (potentialPolarization q hq e he).val c / sqrt V * potentialPhase a (inner ℝ q x)

def partialSpatial (i : Fin 3) (f : ChargeSpatialMomentum → ℝ) (x : ChargeSpatialMomentum) :=
  deriv (fun t : ℝ => f (x+EuclideanSpace.single i t)) 0

/-- The usual oriented curl in the fixed orthonormal spatial coordinates. -/
def spatialCurl (F : ChargeSpatialMomentum → Fin 3 → ℝ) (x : ChargeSpatialMomentum) (c : Fin 3) :=
  partialSpatial (c+1) (fun y => F y (c+2)) x - partialSpatial (c+2) (fun y => F y (c+1)) x

private theorem phase_line (q x : ChargeSpatialMomentum) (i : Fin 3) (t : ℝ) :
    inner ℝ q (x+EuclideanSpace.single i t)=inner ℝ q x+t*q i := by
  rw [inner_add_right,EuclideanSpace.inner_single_right]
  simp

/-- Actual componentwise spatial derivatives, including the quarter-period
interchange of real sine and cosine, give the factor |q|. -/
theorem spatial_curl_standing (q : ChargeSpatialMomentum) (hq : 0<‖q‖)
    (e : UnitVector ChargeSpatialMomentum) (he : inner ℝ q e.val=0) (V : ℝ) (a : ℂ)
    (x : ChargeSpatialMomentum) (c : Fin 3) :
    spatialCurl (standingPotential q hq e he V a) x c =
      ‖q‖*(e.val c / sqrt V * magneticPhase a (inner ℝ q x)) := by
  let p := (potentialPolarization q hq e he).val
  have par (i b : Fin 3) : partialSpatial i (fun y => standingPotential q hq e he V a y b) x =
      (p b / sqrt V)*(magneticPhase a (inner ℝ q x)*q i) := by
    simp only [partialSpatial,standingPotential,phase_line]
    have ds := (((hasDerivAt_id (0:ℝ)).mul_const (q i)).const_add (inner ℝ q x))
    have w := ((dpotential a _).comp 0 ds).const_mul (p b /sqrt V)
    simpa only [Function.comp_apply,id_eq,zero_mul,add_zero,one_mul] using w.deriv
  rw [spatialCurl,par,par]
  have g := congrArg (fun u : ChargeSpatialMomentum => u c) (potential_polarization_geometry q hq e he).2.2
  change crossProduct (WithLp.ofLp q) (WithLp.ofLp p) c = ‖q‖ * e.val c at g
  have coord : q (c+1)*p (c+2) - q (c+2)*p (c+1)=‖q‖*e.val c := by
    fin_cases c <;> exact g
  linear_combination (magneticPhase a (inner ℝ q x) / sqrt V)*coord

theorem physical_standing_phase {L : ℝ} (hL : 0<L) (k : NonzeroWave) (z : Space) :
    standingScalar k z.2 =
      (magneticPhase (amplitude k.val) (inner ℝ (orderedTorusMomentum (fun _ => 2*π/L) k.val) (position L z)):ℂ) := by
  change amplitude k.val*UnitAddTorus.mFourier k.val z.2+conj (amplitude k.val)*UnitAddTorus.mFourier (-k.val) z.2=_
  rw [UnitAddTorus.mFourier_neg,←map_mul,Complex.add_conj,physical_character hL,mul_comm Complex.I,Complex.mul_re]
  simp [magneticPhase]

/-- For every actual magnetic standing mode in the interacting Hamiltonian,
the spatial curl of its corresponding potential equals k times the
normalized magnetic profile, on the physical torus representatives. -/
theorem standing_mode_curl {L : ℝ} (hL : 0<L) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let q := orderedTorusMomentum (fun _ => d) j.2.val
    let A := standingPotential q (photonFrequency_pos hd j) (polarization hd j)
      (polarization_transverse hd j) (L^3) (amplitude j.2.val)
    ∀ᵐ z ∂measure L, (spatialCurl A (position L z) z.1:ℂ)=
      (photonFrequency d j:ℂ)*standingMode hd L j z := by
  intro d hd q A
  let w := vectorWave hd L j (standingScalar j.2)
  filter_upwards [w.coeFn_toLp (p:=2) (𝕜:=ℂ) (measure L)] with z hz
  change _=(photonFrequency d j:ℂ)*(ContinuousMap.toLp 2 _ ℂ w) z
  rw [hz]
  change (spatialCurl A (position L z) z.1:ℂ)=
    (‖q‖:ℂ)*((((polarization hd j).val z.1 /sqrt (L^3):ℝ):ℂ)*standingScalar j.2 z.2)
  rw [physical_standing_phase hL,spatial_curl_standing]
  push_cast
  rfl

/-- The decaying half-space extension of a single real magnetic component.
The depth is independent of the three physical spatial coordinates. -/
def harmonicMagnetic (q : ChargeSpatialMomentum) (D : ℝ) (a : ℂ) (r : ℝ) (x : ChargeSpatialMomentum) :=
  exp (-r*‖q‖)*D*magneticPhase a (inner ℝ q x)

private theorem partial_profile (q x : ChargeSpatialMomentum) (i : Fin 3) (B : ℝ)
    {f : ℝ → ℝ} {s : ℝ} (h : HasDerivAt f s (inner ℝ q x)) :
    partialSpatial i (fun y => B*f (inner ℝ q y)) x =
      B*(s*q i) := by
  simp only [partialSpatial,phase_line]
  have ds := (((hasDerivAt_id (0:ℝ)).mul_const (q i)).const_add (inner ℝ q x))
  have h' : HasDerivAt f s (inner ℝ q x+id (0:ℝ)*q i) := by simpa using h
  have w := (h'.comp 0 ds).const_mul B
  simpa only [Function.comp_apply,id_eq,zero_mul,add_zero,one_mul] using w.deriv

private theorem depth_derivative (q : ChargeSpatialMomentum) (B t : ℝ) :
    deriv (fun u : ℝ => exp (-u*‖q‖)*B) t=exp (-t*‖q‖)*(-‖q‖*B) := by
  have h := (((hasDerivAt_id t).neg.mul_const ‖q‖).exp).mul_const B
  convert h.deriv using 1
  simp [id_eq]
  ring

/-- The Poisson multiplier solves the half-space Laplace equation with
the claimed boundary value and decays at infinite depth. -/
theorem harmonic_magnetic_extension (q : ChargeSpatialMomentum) (hq : 0<‖q‖)
    (D : ℝ) (a : ℂ) (r : ℝ) (x : ChargeSpatialMomentum) :
    harmonicMagnetic q D a 0 x=D*magneticPhase a (inner ℝ q x) ∧
    Filter.Tendsto (fun t => harmonicMagnetic q D a t x) Filter.atTop (nhds 0) ∧
    deriv (fun t => deriv (fun u => harmonicMagnetic q D a u x) t) r+
      (∑ i : Fin 3, partialSpatial i (partialSpatial i (harmonicMagnetic q D a r)) x)=0 := by
  let θ := inner ℝ q x
  let h := exp (-r*‖q‖)
  have normsq : ∑ i : Fin 3, q i ^2 = ‖q‖^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_dot]
    simp only [dotProduct,sq]; rfl
  refine ⟨by simp [harmonicMagnetic],?_,?_⟩
  · have decay := (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hq))).mul_const
      (D*magneticPhase a θ)
    simpa only [harmonicMagnetic,Function.comp_apply,neg_mul,mul_comm (-‖q‖),id_eq,zero_mul,mul_assoc,θ,mul_neg,mul_comm ‖q‖] using decay
  · have radial (t : ℝ) : deriv (fun u => harmonicMagnetic q D a u x) t =
        exp (-t*‖q‖)*(-‖q‖*(D*magneticPhase a θ)) := by
      simpa only [harmonicMagnetic,mul_assoc,θ] using depth_derivative q (D*magneticPhase a θ) t
    simp_rw [radial]
    rw [depth_derivative]
    have one (i : Fin 3) (y : ChargeSpatialMomentum) :
        partialSpatial i (harmonicMagnetic q D a r) y =
          (-(h*D*q i))*potentialPhase a (inner ℝ q y) := by
      change partialSpatial i (fun z => (h*D)*magneticPhase a (inner ℝ q z)) y = _
      rw [partial_profile q y i (h*D) (dmagnetic ..)]
      ring
    have two (i : Fin 3) : partialSpatial i (partialSpatial i (harmonicMagnetic q D a r)) x =
        -(h*D*magneticPhase a θ)*q i^2 := by
      rw [show partialSpatial i (harmonicMagnetic q D a r)=_ from funext (one i)]
      rw [partial_profile _ _ _ _ (dpotential ..)]
      dsimp only [θ]; ring
    simp_rw [two]
    rw [←Finset.mul_sum,normsq]
    dsimp only [h]
    ring

/-- At every fixed depth the harmonic extension of the physical curl is
the exact magnetic Fourier multiplier used in the interacting current. -/
theorem standing_mode_harmonic_curl {L : ℝ} (hL : 0<L) (j : MaxwellMode) (r : ℝ) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let q := orderedTorusMomentum (fun _ => d) j.2.val
    let A := standingPotential q (photonFrequency_pos hd j) (polarization hd j)
      (polarization_transverse hd j) (L^3) (amplitude j.2.val)
    ∀ᵐ z ∂measure L,
      let u := harmonicMagnetic q (‖q‖*((polarization hd j).val z.1/sqrt (L^3))) (amplitude j.2.val)
      u 0 (position L z)=spatialCurl A (position L z) z.1 ∧
      (u r (position L z):ℂ) = ((exp (-r*photonFrequency d j)*photonFrequency d j:ℝ):ℂ)*standingMode hd L j z := by
  intro d hd q A
  filter_upwards [standing_mode_curl hL j] with z hz
  dsimp only
  have boundary := spatial_curl_standing q (photonFrequency_pos hd j) (polarization hd j) (polarization_transverse hd j)
    (L^3) (amplitude j.2.val) (position L z) z.1
  refine ⟨by rw [boundary]; simp [harmonicMagnetic,mul_assoc],?_⟩
  have scaled : harmonicMagnetic q (‖q‖*((polarization hd j).val z.1/sqrt (L^3)))
      (amplitude j.2.val) r (position L z) = exp (-r*‖q‖)*spatialCurl A (position L z) z.1 := by
    rw [boundary]; simp only [harmonicMagnetic]; ring
  rw [scaled,Complex.ofReal_mul,hz,Complex.ofReal_mul,mul_assoc]
  rfl

/-- A periodic representative of the potential's quarter-period scalar.
Its two opposite Fourier coefficients differ from the magnetic ones only
by unit phases. -/
def torusPotentialScalar (k : NonzeroWave) : C(Torus,ℂ) :=
  let b := -Complex.I*amplitude k.val
  b • UnitAddTorus.mFourier k.val+conj b • UnitAddTorus.mFourier (-k.val)

theorem physical_potential_phase {L : ℝ} (hL : 0<L) (k : NonzeroWave) (z : Space) :
    torusPotentialScalar k z.2 =
      (potentialPhase (amplitude k.val) (inner ℝ (orderedTorusMomentum (fun _ => 2*π/L) k.val) (position L z)):ℂ) := by
  let b := -Complex.I*amplitude k.val
  change b*UnitAddTorus.mFourier k.val z.2+conj b*UnitAddTorus.mFourier (-k.val) z.2=_
  rw [UnitAddTorus.mFourier_neg,←map_mul,Complex.add_conj,physical_character hL,mul_comm Complex.I,Complex.mul_re]
  simp [potentialPhase,b,Complex.mul_re,Complex.mul_im]
  ring

theorem torus_potential_normalized (k : NonzeroWave) :
    (∫ x,torusPotentialScalar k x*conj (torusPotentialScalar k x) ∂haar)=1 := by
  let U := ContinuousMap.toLp (E:=ℂ) 2 haar ℂ
  have he (p q : OrderedHopWinding) :
      inner ℂ (U (UnitAddTorus.mFourier p)) (U (UnitAddTorus.mFourier q))=if p=q then 1 else 0 :=
    orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier p q
  have opp : k.val≠-k.val := by
    intro e; apply k.property; funext i
    have w := congrFun e i
    change k.val i = -k.val i at w
    change k.val i=0; omega
  have sqv : ((sqrt 2:ℂ)⁻¹)^2=(2:ℂ)⁻¹ := by
    rw [inv_pow,←Complex.ofReal_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num
  rw [←ContinuousMap.inner_toLp]
  change inner ℂ (U _) (U _)=_
  simp only [torusPotentialScalar,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,he,
    if_true,if_neg opp,if_neg (Ne.symm opp),mul_zero,zero_add,add_zero,mul_one,
    Complex.conj_conj,map_mul,map_neg,Complex.conj_I,neg_neg]
  unfold amplitude
  split <;> simp only [map_inv₀,Complex.conj_ofReal,map_mul,Complex.conj_I]
  all_goals ring_nf; simp [sqv]

/-- The periodic potential has spatial L² norm one with the same physical
volume measure as the current projection. -/
theorem standing_potential_normalized {L : ℝ} (hL : 0<L) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let q := orderedTorusMomentum (fun _ => d) j.2.val
    let A := standingPotential q (photonFrequency_pos hd j) (polarization hd j)
      (polarization_transverse hd j) (L^3) (amplitude j.2.val)
    (∫ z, (A (position L z) z.1:ℂ)*conj (A (position L z) z.1:ℂ) ∂measure L)=1 := by
  intro d hd q A
  let p := potentialPolarization q (photonFrequency_pos hd j) (polarization hd j) (polarization_transverse hd j)
  let V := L^3
  let u := torusPotentialScalar j.2
  let w (z : Space) : ℂ := ((p.val z.1 /sqrt V:ℝ):ℂ)*u z.2
  have hw (z : Space) : (A (position L z) z.1:ℂ)=w z := by
    dsimp only [A,standingPotential,w,u]
    rw [physical_potential_phase hL,Complex.ofReal_mul]
  simp_rw [hw]
  have co : Continuous w :=
    ((continuous_of_discreteTopology (f:=fun c : Fin 3 => ((p.val c /sqrt V:ℝ):ℂ))).comp continuous_fst).mul (u.continuous.comp continuous_snd)
  rw [measure,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos hL 3).le,
    integral_prod (fun z : Space => w z * conj (w z)) ((co.mul (Complex.continuous_conj.comp co)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_count,Complex.real_smul]
  have component (c : Fin 3) : (∫ x, w (c,x)*conj (w (c,x)) ∂haar)=((p.val c^2/V:ℝ):ℂ) := by
    have f (x : Torus) : w (c,x)*conj (w (c,x))=((p.val c /sqrt V:ℝ):ℂ)^2*(u x*conj (u x)) := by
      simp [w,map_mul]; ring
    simp_rw [f]
    rw [integral_const_mul,torus_potential_normalized,mul_one,←Complex.ofReal_pow,div_pow,sq_sqrt (pow_pos hL 3).le]
  simp_rw [component]
  have hnorm := (inner_dot p.val p.val).symm.trans (real_inner_self_eq_norm_sq p.val)
  rw [p.property,one_pow] at hnorm
  have hsum : ∑ c, p.val c^2=1 := by simpa only [sq,dotProduct] using hnorm
  rw [←Complex.ofReal_sum,←Finset.sum_div,hsum]
  push_cast
  field_simp [V,Complex.ofReal_ne_zero.mpr hL.ne']
  exact (Complex.ofReal_pow L 3).symm

end UV.ThermalPair.Smeared.Interaction.Cube

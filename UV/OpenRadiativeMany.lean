import UV.OpenRadiativePole
import UV.ContinueThinCurrentSmearing
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Pi

/-! The smooth 248-ball charged endpoint and positive-energy denominators
for the exclusive many-photon tree test on a fixed sector plane. -/

noncomputable section
namespace UV.OpenRadiativeMany
open Metric Real Set MeasureTheory MeasureTheory.Measure UV.SectorPlane UV.FurtherOptical
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace

abbrev Ball := WilsonBallSpace (Fin 248)

/-- Squared, as-yet unnormalized boundary-state amplitude on the A4 ball. -/
def weight (x : Ball) : ℝ := (expNegInvGlue (1-‖x‖^2))^2

private theorem weight_smooth : ContDiff ℝ ∞ weight := by
  exact (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).pow 2

private theorem weight_support : Function.support weight = Metric.ball 0 1 := by
  ext x
  simp only [Function.mem_support,weight,ne_eq,pow_eq_zero_iff (by decide : 2≠0),
    expNegInvGlue.zero_iff_nonpos,not_le,Metric.mem_ball,dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg x, sq_nonneg (‖x‖-1)]

private theorem weight_compact : HasCompactSupport weight := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Ball) 1)
  intro x hx
  by_contra h
  exact hx (Metric.ball_subset_closedBall (weight_support ▸ h))

def normalization : ℝ := ∫ x : Ball, weight x

theorem normalization_pos : 0 < normalization := by
  change 0 < ∫ x : Ball, weight x
  rw [integral_pos_iff_support_of_nonneg (f := weight) (fun x => sq_nonneg _)
    (weight_smooth.continuous.integrable_of_hasCompactSupport weight_compact),weight_support]
  exact measure_ball_pos volume 0 zero_lt_one

private def state : 𝓢(Ball,ℂ) :=
  (weight_compact.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp weight_smooth)

private def wave (p x : Ball) : ℂ := Complex.exp (((⟪p,x⟫ : ℝ):ℂ)*Complex.I)

/-- Characteristic function of the state's squared amplitude, normalized with
the same geometric ball law as the unweighted endpoint. -/
def mark (p : Ball) : ℂ := (∫ x : Ball, wave p x * (weight x:ℂ)) / (normalization:ℂ)

theorem mark_zero : mark 0 = 1 := by
  simp only [mark,wave,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,integral_complex_ofReal]
  exact div_self (Complex.ofReal_ne_zero.mpr normalization_pos.ne')

private theorem Fourier_mark (p : Ball) :
    (SchwartzMap.fourierTransformCLM ℂ state) ((-(2*π)⁻¹) • p) =
      ∫ x : Ball, wave p x * (weight x:ℂ) := by
  change Real.fourierIntegral (fun x => (weight x:ℂ)) _ = _
  rw [Real.fourierIntegral_eq']
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [inner_smul_right,real_inner_comm p x]
  have hp : -2*π*(-(2*π)⁻¹*⟪p,x⟫) = ⟪p,x⟫ := by field_simp
  rw [hp]
  rfl

/-- Reweighting the existing normalized uniform ball measure gives the same
Fourier amplitude, since the squared state vanishes off the open ball. -/
theorem same_ball_law (p : Ball) :
    mark p = (∫ x, wave p x * (weight x:ℂ) ∂wilsonBallMeasure (Fin 248)) /
      ((∫ x, weight x ∂wilsonBallMeasure (Fin 248) : ℝ):ℂ) := by
  let A := Metric.ball (0 : Ball) 1
  let c := ((volume A)⁻¹).toReal
  have hc : 0<c := by
    apply ENNReal.toReal_pos
    · exact ENNReal.inv_ne_zero.mpr measure_ball_ne_top
    · exact ENNReal.inv_ne_top.mpr (measure_ball_pos volume 0 zero_lt_one).ne'
  have hz (x : Ball) (hx : x ∉ A) : weight x = 0 := by
    by_contra hn
    exact hx (show x ∈ Metric.ball (0 : Ball) 1 from weight_support ▸ hn)
  unfold wilsonBallMeasure ProbabilityTheory.cond
  rw [integral_smul_measure, integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx];simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  change mark p = (c • _) / ((c * normalization : ℝ):ℂ)
  rw [Complex.real_smul,Complex.ofReal_mul,mark,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc.ne')]

@[fun_prop] theorem mark_continuous : Continuous mark := by
  have q : Continuous (fun p : Ball => (-(2*π)⁻¹) • p) := continuous_const.smul continuous_id
  have eq : mark = fun p : Ball => (SchwartzMap.fourierTransformCLM ℂ state) ((-(2*π)⁻¹) • p) /
      (normalization:ℂ) := funext fun p => by rw [Fourier_mark,mark]
  rw [eq]
  exact ((SchwartzMap.fourierTransformCLM ℂ state).continuous.comp q).div_const _

/-- The bound holds simultaneously for every direction, including every
physical unit direction. Frequency here uses exp(i p·x), without 2π. -/
theorem mark_rapid (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p : Ball,
    (1+‖p‖)^N * ‖mark p‖ ≤ C := by
  let F := SchwartzMap.fourierTransformCLM ℂ state
  let B := (2:ℝ)^N * ((Finset.Iic (N,0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)) F
  have B0 : 0 ≤ B := mul_nonneg (by positivity) (apply_nonneg _ _)
  have hn := normalization_pos
  refine ⟨1+(2*π)^N*B/normalization, by positivity,?_⟩
  intro p
  let q := (-(2*π)⁻¹) • p
  have h : (1+‖q‖)^N*‖F q‖ ≤ B := by
    simpa [B] using (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N,0))
      (k := N) (n := 0) le_rfl le_rfl F q)
  have normq : ‖q‖ = (2*π)⁻¹*‖p‖ := by simp [q,norm_smul,Real.pi_pos.le]
  have rel : 1+‖p‖ ≤ (2*π)*(1+‖q‖) := by
    rw [normq,mul_add,←mul_assoc,mul_inv_cancel₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0≤1+‖p‖ by positivity) rel N) (norm_nonneg (F q))
  rw [mul_pow,mul_assoc] at h'
  have b := h'.trans (mul_le_mul_of_nonneg_left h (pow_nonneg (by positivity) N))
  have eq : mark p = F q / (normalization:ℂ) := by rw [mark,show F q=_ from Fourier_mark p]
  rw [eq,norm_div,Complex.norm_real,Real.norm_of_nonneg normalization_pos.le,←mul_div_assoc]
  exact (div_le_div_of_nonneg_right b normalization_pos.le).trans (by linarith)

/-- Total energy and spatial virtuality of a charged line after emission
of a subset of real, positive-energy photons on the chosen sector plane. -/
def chargedEnergy (m : ℝ) (p : Spatial) := sqrt (m^2+‖p‖^2)

def totalEnergy {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) :=
  chargedEnergy m p + ∑ i, r i

def virtuality {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ)
    (u : Fin n → UnitVector Spatial) (S : Finset (Fin n)) :=
  (chargedEnergy m p + ∑ i ∈ S, r i)^2 - ‖p + ∑ i ∈ S, r i • (u i).val‖^2 - m^2

/-- The numerator of every intermediate denominator obeys the same lower
bound regardless of relative photon angles, including collinear momenta. -/
theorem subset_virtuality {m : ℝ} (hm : 0<m) {n : ℕ} (p : Spatial) (r : Fin n → ℝ)
    (hr : ∀ i, 0≤r i) (u : Fin n → UnitVector Spatial) (S : Finset (Fin n)) :
    (m^2/totalEnergy m p r)*(∑ i ∈ S, r i) ≤ virtuality m p r u S := by
  let E := chargedEnergy m p
  let s := ∑ i ∈ S, r i
  let W := totalEnergy m p r
  have hsq : E^2=m^2+‖p‖^2 := sq_sqrt (by positivity)
  have E0 : 0 ≤ E := sqrt_nonneg _
  have Ep : ‖p‖ ≤ E := by nlinarith [norm_nonneg p, sq_nonneg m]
  have Em : m ≤ E := by nlinarith [sq_nonneg ‖p‖]
  have EW : E ≤ W := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hr i)
  have W0 := hm.trans_le (Em.trans EW)
  have s0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hr i
  have hmom : ‖p+∑ i ∈ S, r i • (u i).val‖ ≤ ‖p‖+s := by
    apply (norm_add_le _ _).trans
    apply add_le_add_left
    apply (norm_sum_le _ _).trans
    simp only [norm_smul,Real.norm_of_nonneg (hr _),(u _).property,mul_one,le_refl,s]
  have hmom2 := pow_le_pow_left₀ (norm_nonneg _) hmom 2
  have hcoef : m^2/W ≤ 2*(E-‖p‖) := by
    apply (div_le_iff₀ W0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr Ep) (show 0≤2*W-E-‖p‖ by linarith)]
  change m^2/W*s ≤ (E+s)^2-_-m^2
  exact (mul_le_mul_of_nonneg_right hcoef s0).trans (by nlinarith)

/-- Positive rest-frame energy bounds every tested photon radius, even for
directions arbitrarily close to collinear. -/
def restEnergy {n : ℕ} (m : ℝ) (u : Fin n → UnitVector Spatial) (r : Fin n → ℝ) :=
  totalEnergy m (-(∑ i, |r i| • (u i).val)) (fun i => |r i|)

theorem rest_bounds {n : ℕ} {m : ℝ} (hm : 0<m) (u : Fin n → UnitVector Spatial)
    (r : Fin n → ℝ) :
    m ≤ restEnergy m u r ∧ ∀ i, |r i| ≤ restEnergy m u r := by
  let p := -(∑ i, |r i| • (u i).val)
  have E0 : 0≤chargedEnergy m p := sqrt_nonneg _
  have eq : (chargedEnergy m p)^2=m^2+‖p‖^2 := sq_sqrt (by positivity)
  have mE : m ≤ chargedEnergy m p := by nlinarith [sq_nonneg ‖p‖]
  have s0 : 0≤∑ j, |r j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change m ≤ chargedEnergy m p+_ ∧ ∀ i, |r i| ≤ chargedEnergy m p+_
  refine ⟨by linarith,fun i => ?_⟩
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (r j)) (Finset.mem_univ i)
  linarith

/-- Endpoint decay in the physical energy, evaluated on the actual invariant
mass W²-m² and a true unit direction in the 248-dimensional ball. -/
theorem energy_decay {m L : ℝ} (hm : 0<m) (hL : 0<L) (d : UnitVector Ball) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ W : ℝ, m ≤ W →
      (1+W)^N * ‖mark ((L^2*(W^2-m^2)) • d.val)‖ ≤ C := by
  let a := L^2*m
  have a0 : 0<a := by dsimp [a]; positivity
  let K := 1+m+a⁻¹
  have ha : a⁻¹ ≤ K := by dsimp [K]; linarith
  have hk : 0<K := (inv_pos.mpr a0).trans_le ha
  obtain ⟨B,hB,bound⟩ := mark_rapid N
  refine ⟨K^N*B,mul_pos (pow_pos hk _) hB,?_⟩
  intro W hW
  let z := L^2*(W^2-m^2)
  have low : a*(W-m) ≤ z := by
    dsimp [a,z]
    apply (show L^2*m*(W-m) = L^2*(m*(W-m)) by ring).le.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hW) (hm.trans_le hW).le]
  have z0 : 0≤z := (mul_nonneg a0.le (sub_nonneg.mpr hW)).trans low
  have small : W-m ≤ a⁻¹*z := by
    have h := mul_le_mul_of_nonneg_left low (inv_nonneg.mpr a0.le)
    simpa only [←mul_assoc,inv_mul_cancel₀ a0.ne',one_mul] using h
  have hK : 1+W ≤ K*(1+z) := by
    have h := mul_le_mul_of_nonneg_right ha z0
    dsimp [K] at *
    nlinarith [inv_pos.mpr a0]
  have eq : ‖z • d.val‖=z := by rw [norm_smul,d.property,Real.norm_of_nonneg z0,mul_one]
  have h := bound (z • d.val)
  rw [eq] at h
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0≤1+W) hK N)
    (norm_nonneg (mark (z • d.val)))
  rw [mul_pow,mul_assoc] at v
  exact v.trans (mul_le_mul_of_nonneg_left h (pow_nonneg hk.le N))

/-- The radial density majorizing the squared tree row after the manuscript's
IR tests, with the rest recoil computed from all photon directions. The
absolute-value extension permits integration over all ℝⁿ and hence over the
physical positive radii. -/
def testedBudgetWith (F : Ball → ℂ) {n : ℕ} (m L : ℝ) (d : UnitVector Ball) (u : Fin n → UnitVector Spatial)
    (r : Fin n → ℝ) :=
  let W := restEnergy m u r
  (W/m)^(4*n) * ‖F ((L^2*(W^2-m^2)) • d.val)‖^2 * ∏ i, (|r i|/(m+|r i|)^2)

abbrev testedBudget {n : ℕ} (m L : ℝ) (d : UnitVector Ball) (u : Fin n → UnitVector Spatial)
    (r : Fin n → ℝ) := testedBudgetWith mark m L d u r

private def envelope {n : ℕ} (r : Fin n → ℝ) := ∏ i, ((1+|r i|)^2)⁻¹

private theorem envelope_integrable (n : ℕ) : Integrable (@envelope n) volume := by
  have h : Integrable (fun x : ℝ => (1+‖x‖)^(-2:ℝ)) :=
    integrable_one_add_norm (by norm_num)
  have eq : (fun x : ℝ => (1+‖x‖)^(-2:ℝ)) = fun x => ((1+|x|)^2)⁻¹ := by
    funext x
    rw [rpow_neg (by positivity),rpow_two,Real.norm_eq_abs]
  rw [eq] at h
  exact Integrable.fintype_prod (fun _ : Fin n => h)

private theorem testedBudget_bound {m L : ℝ} (hm : 0<m) (hL : 0<L) (n : ℕ)
    (d : UnitVector Ball) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Fin n → UnitVector Spatial) (r : Fin n → ℝ),
      ‖testedBudget m L d u r‖ ≤ C*envelope r := by
  obtain ⟨B,hB,decay⟩ := energy_decay hm hL d (3*n)
  refine ⟨(B^2/m^(4*n))*m⁻¹^n, by positivity,?_⟩
  intro u r
  let W := restEnergy m u r
  let G := ‖mark ((L^2*(W^2-m^2)) • d.val)‖
  let R := 1+W
  obtain ⟨mW,ri⟩ := rest_bounds hm u r
  change m≤W at mW
  have W0 := hm.trans_le mW
  have R0 : 0<R := by dsimp [R]; positivity
  have G0 : 0≤G := norm_nonneg _
  have dB : R^(3*n)*G ≤ B := decay W mW
  have b2 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg R0.le _) G0) dB 2
  have dsq : R^(6*n)*G^2 ≤ B^2 := by
    simpa only [mul_pow,←pow_mul,show 3*n*2=6*n by omega] using b2
  let P := ∏ i, (1+|r i|)^2
  have P0 : 0<P := Finset.prod_pos fun i _ => by positivity
  have prodle : P ≤ R^(2*n) := by
    apply (Finset.prod_le_prod (fun i _ => sq_nonneg (1+|r i|)) (fun i _ =>
      pow_le_pow_left₀ (by positivity : 0≤1+|r i|) (add_le_add_left (ri i) 1) 2)).trans_eq
    simp [←pow_mul,R,W]
  have V : P*W^(4*n)*G^2 ≤ B^2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul prodle
      (pow_le_pow_left₀ W0.le (show W ≤ R by dsimp [R]; linarith) _) (pow_nonneg W0.le _) (pow_nonneg R0.le _))
      (sq_nonneg _)).trans ?_
    simpa only [←pow_add,show 2*n+4*n=6*n by omega] using dsq
  have hf (i : Fin n) : |r i|/(m+|r i|)^2 ≤ m⁻¹ := by
    rw [div_le_iff₀ (sq_pos_of_pos (add_pos_of_pos_of_nonneg hm (abs_nonneg _))),← div_eq_inv_mul,le_div_iff₀ hm]
    nlinarith [sq_nonneg m,sq_nonneg |r i|,mul_nonneg hm.le (abs_nonneg (r i))]
  have hprod : (∏ i, |r i|/(m+|r i|)^2) ≤ m⁻¹^n :=
    (Finset.prod_le_prod (fun i _ => div_nonneg (abs_nonneg _) (sq_nonneg _)) (fun i _ => hf i)).trans_eq (by simp)
  have hG : (W/m)^(4*n)*G^2 ≤ (B^2/m^(4*n))/P := by
    rw [le_div_iff₀ P0,div_pow]
    calc
      _ = (P*W^(4*n)*G^2)/m^(4*n) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right V (pow_nonneg hm.le _)
  have hp : envelope r=P⁻¹ := by simp only [envelope,P,Finset.prod_inv_distrib]
  have hnn : 0≤testedBudget m L d u r := by
    change 0 ≤ (W/m)^_*G^2*_
    positivity
  rw [Real.norm_of_nonneg hnn,hp]
  apply (mul_le_mul hG hprod (Finset.prod_nonneg fun i _ => div_nonneg (abs_nonneg _) (sq_nonneg _))
    (div_nonneg (div_nonneg (sq_nonneg B) (pow_nonneg hm.le _)) P0.le)).trans_eq
  ring

/-- Every fixed multiplicity has a finite tested radial budget, uniformly over
unit photon directions. This uses the single smooth geometric endpoint mark
on the total invariant mass. -/
theorem tested_integrable {m L : ℝ} (hm : 0<m) (hL : 0<L) (n : ℕ)
    (d : UnitVector Ball) (u : Fin n → UnitVector Spatial) :
    Integrable (testedBudget m L d u) volume := by
  obtain ⟨C,_,h⟩ := testedBudget_bound hm hL n d
  apply ((envelope_integrable n).const_mul C).mono' _ (ae_of_all _ (h u))
  unfold testedBudget testedBudgetWith restEnergy totalEnergy chargedEnergy
  apply Measurable.aestronglyMeasurable
  fun_prop

open UV.Carrier
open scoped Matrix.Norms.L2Operator

/-- Either character of the geometrically displaced quadratic denominator,
including its common real boundary value away from the shell. -/
def pole {E : Type*} [NormedAddCommGroup E] (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) (D : ℝ) : ℂ :=
  match h with
  | none => (D:ℂ)⁻¹
  | some η =>
    let v := quotientCharacterEquiv (plane.poleInverse ε η D)
    if c then v.1 else v.2

private theorem pole_bound {E : Type*} [NormedAddCommGroup E] (plane : Plane E)
    (ε : Evolution) (h : Option Height) (c : Bool) {D : ℝ} (hD : 0<D) :
    ‖pole plane ε h c D‖ ≤ D⁻¹ := by
  cases h with
  | none => simp [pole,Real.norm_of_nonneg hD.le]
  | some η =>
    obtain ⟨ha,hb⟩ := OpenRadiativeCut.character_pole_squares plane ε η D
    have hk : ‖pole plane ε (some η) c D‖^2=(D^2+(η:ℝ)^2)⁻¹ := by
      cases c <;> assumption
    have le := inv_anti₀ (sq_pos_of_pos hD) (le_add_of_nonneg_right (sq_nonneg (η:ℝ)))
    rw [←hk,←inv_pow] at le
    nlinarith [inv_pos.mpr hD,norm_nonneg (pole plane ε (some η) c D)]

/-- One transversely polarized Dirac factor in Hamiltonian form
(a + βm + α·q) α·v, with its quadratic pole and r/(m+r) infrared test. -/
def treeLeg {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ)
    (u v : Fin n → UnitVector Spatial) (S : Finset (Fin n)) (i : Fin n) : DiracMatrix :=
  let a := chargedEnergy m p+∑ j ∈ S, r j
  let q := p+∑ j ∈ S, r j • (u j).val
  (((r i/(m+r i):ℝ):ℂ)*pole plane ε h c (virtuality m p r u S)) •
    (((a:ℂ) • (1:DiracMatrix) + diracSlash (thinSpatialPoint m q)) *
      diracSlash (NextOpticalRadial.spinCoefficients 0 1 (v i)))

theorem treeLeg_bound {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E)
    (ε : Evolution) (h : Option Height) (c : Bool) {m : ℝ} (hm : 0<m) (p : Spatial)
    (r : Fin n → ℝ) (hr : ∀ i, 0≤r i) (u v : Fin n → UnitVector Spatial)
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) :
    ‖treeLeg plane ε h c m p r u v S i‖ ≤ 3*(totalEnergy m p r/m)^2/(m+r i) := by
  let W := totalEnergy m p r
  let E₀ := chargedEnergy m p
  let s := ∑ j ∈ S, r j
  let a := E₀+s
  let q := p+∑ j ∈ S, r j • (u j).val
  let D := virtuality m p r u S
  have sqE : E₀^2=m^2+‖p‖^2 := sq_sqrt (by positivity)
  have E0 : 0≤E₀ := sqrt_nonneg _
  have Em : m≤E₀ := by nlinarith [sq_nonneg ‖p‖]
  have Ep : ‖p‖≤E₀ := by nlinarith [sq_nonneg m,norm_nonneg p]
  have s0 : 0≤s := Finset.sum_nonneg fun j _ => hr j
  have ssum : s ≤ ∑ j, r j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hr j)
  have aW : a ≤ W := add_le_add_left ssum E₀
  have a0 : 0<a := lt_of_lt_of_le (hm.trans_le Em) (le_add_of_nonneg_right s0)
  have W0 := a0.trans_le aW
  have mW : m≤W := Em.trans ((le_add_of_nonneg_right s0).trans aW)
  have qle : ‖q‖ ≤ a := by
    refine (norm_add_le _ _).trans (add_le_add Ep ((norm_sum_le _ _).trans_eq ?_))
    simp only [norm_smul,Real.norm_of_nonneg (hr _),(u _).property,mul_one,s]
  have Hle : ‖diracSlash (thinSpatialPoint m q)‖ ≤ 2*W := by
    rw [wilson_slash_opnorm]
    have qm := (pow_le_pow_left₀ (norm_nonneg _) (qle.trans aW) 2)
    have mm := pow_le_pow_left₀ hm.le mW 2
    nlinarith [thinSpatialPoint_norm_sq m q,norm_nonneg (thinSpatialPoint m q),sq_nonneg W]
  have Hnum : ‖(a:ℂ) • (1:DiracMatrix) + diracSlash (thinSpatialPoint m q)‖ ≤ 3*W := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg a0.le]
    linarith
  have hj : ‖((a:ℂ) • (1:DiracMatrix) + diracSlash (thinSpatialPoint m q)) *
      diracSlash (NextOpticalRadial.spinCoefficients 0 1 (v i))‖ ≤ 3*W := by
    apply (norm_mul_le _ _).trans
    simpa only [(sea_physical_slot_current_norm _).2,mul_one] using Hnum
  by_cases zero : r i=0
  · simp only [treeLeg,zero,zero_div,Complex.ofReal_zero,zero_mul,zero_smul,norm_zero]
    positivity
  have ri0 := (hr i).lt_of_ne' zero
  have mi : 0<m+r i := add_pos hm ri0
  have denom := subset_virtuality hm p r hr u S
  have low : m^2/W*r i ≤ D := (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j (_ : j ∈ S) => hr j) hi) (by positivity : 0≤m^2/W)).trans denom
  have lowerpos : 0<m^2/W*r i := by positivity
  have hh := (pole_bound plane ε h c (lowerpos.trans_le low)).trans (inv_anti₀ lowerpos low)
  change ‖((↑(r i/(m+r i))*pole plane ε h c D):ℂ) • _‖ ≤ _
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg ri0.le mi.le)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hh (div_nonneg ri0.le mi.le))
    hj (norm_nonneg _) (by positivity)).trans_eq
  change r i/(m+r i)*(m^2/W*r i)⁻¹*(3*W)=3*(W/m)^2/(m+r i)
  field_simp

/-- Prefixes are the propagating subsets in this ordering. The last emitted
photon is on the left in the ordered product acting on the outgoing spinor. -/
def treeWord {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ)
    (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) : DiracMatrix :=
  (List.ofFn (fun j => treeLeg plane ε h c m p r u v ((Finset.Iic j).map σ.toEmbedding) (σ j))).reverse.prod

theorem treeWord_bound {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) {m : ℝ} (hm : 0<m) (p : Spatial) (r : Fin n → ℝ)
    (hr : ∀ i, 0≤r i) (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) :
    ‖treeWord plane ε h c m p r u v σ‖ ≤
      (3*(totalEnergy m p r/m)^2)^n * ∏ i, (m+r i)⁻¹ := by
  let A := fun j => treeLeg plane ε h c m p r u v ((Finset.Iic j).map σ.toEmbedding) (σ j)
  have hA (j) : ‖A j‖ ≤ 3*(totalEnergy m p r/m)^2/(m+r (σ j)) :=
    treeLeg_bound plane ε h c hm p r hr u v _ (Finset.mem_map.mpr ⟨j,Finset.mem_Iic.mpr le_rfl,rfl⟩)
  have hW := List.norm_prod_le (List.ofFn A).reverse
  rw [List.map_reverse,List.prod_reverse,List.map_ofFn,List.prod_ofFn] at hW
  apply (hW.trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hA j))).trans_eq
  simp only [div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [Equiv.prod_comp σ (fun i => (m+r i)⁻¹)]
  simp only [mul_pow]

/-- A left spin test of operator norm at most one. Identity retains the full
four-component row and the positive rest projection selects the tested band. -/
abbrev SpinTest := {Q : DiracMatrix // ‖Q‖ ≤ 1}

def identityTest : SpinTest := ⟨1,norm_one.le⟩

def positiveTest {m : ℝ} (hm : 0<m) : SpinTest :=
  ⟨seaEnergyBand true m 0,sea_energy_band_contraction true hm 0⟩

/-- The full tree row with all orderings, a left spin test and the positive charged band.
The unit charge and physical angular factors can be restored by a constant at
each fixed multiplicity. -/
def treeRow (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ)
    (u v : Fin n → UnitVector Spatial) : DiracMatrix :=
  Q.val * (∑ σ : Equiv.Perm (Fin n), treeWord plane ε h c m p r u v σ) * seaEnergyBand true m p

private theorem treeRow_bound (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) {m : ℝ} (hm : 0<m) (p : Spatial) (r : Fin n → ℝ)
    (hr : ∀ i, 0≤r i) (u v : Fin n → UnitVector Spatial) :
    ‖treeRow Q plane ε h c m p r u v‖ ≤
      (n.factorial:ℝ)*((3*(totalEnergy m p r/m)^2)^n * ∏ i, (m+r i)⁻¹) := by
  let A := ∑ σ : Equiv.Perm (Fin n), treeWord plane ε h c m p r u v σ
  have hp : ‖treeRow Q plane ε h c m p r u v‖ ≤ ‖A‖ := by
    apply (norm_mul_le _ _).trans
    have g := mul_le_mul (norm_mul_le Q.val A) (sea_energy_band_contraction true hm p)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mul_one] at g
    exact g.trans (mul_le_of_le_one_left (norm_nonneg A) Q.property)
  apply hp.trans ((norm_sum_le _ _).trans ?_)
  apply (Finset.sum_le_sum fun σ _ => treeWord_bound plane ε h c hm p r hr u v σ).trans_eq
  simp [Fintype.card_perm]

abbrev Directions (n : ℕ) := (Fin n → UnitVector Spatial) × (Fin n → UnitVector Spatial)

def cutWith (F : Ball → ℂ) (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) (m L : ℝ) (d : UnitVector Ball)
    (z : Directions n × (Fin n → ℝ)) :=
  let u := z.1.1
  let r := fun i => |z.2 i|
  let p := -(∑ i, r i • (u i).val)
  let W := restEnergy m u z.2
  (∏ i, r i) * ‖F ((L^2*(W^2-m^2)) • d.val) • treeRow Q plane ε h c m p r u z.1.2‖^2

abbrev treeCut (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) (m L : ℝ) (d : UnitVector Ball)
    (z : Directions n × (Fin n → ℝ)) := cutWith mark Q plane ε h c m L d z

theorem cut_le_budget (F : Ball → ℂ) (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (h : Option Height) (c : Bool) {m : ℝ} (hm : 0<m) (L : ℝ) (d : UnitVector Ball)
    (z : Directions n × (Fin n → ℝ)) :
    ‖cutWith F Q plane ε h c m L d z‖ ≤ ((n.factorial:ℝ)*3^n)^2*‖testedBudgetWith F m L d z.1.1 z.2‖ := by
  let u := z.1.1
  let v := z.1.2
  let r := fun i => |z.2 i|
  let p := -(∑ i, r i • (u i).val)
  let W := totalEnergy m p r
  let G := F ((L^2*(W^2-m^2)) • d.val)
  let A := treeRow Q plane ε h c m p r u v
  have hr (i) : 0≤r i := abs_nonneg _
  have R := treeRow_bound Q plane ε h c hm p r hr u v
  have R2 := pow_le_pow_left₀ (norm_nonneg A) R 2
  change ‖(∏ i, r i)*‖G • A‖^2‖ ≤ ((n.factorial:ℝ)*3^n)^2 *
    ‖(W/m)^(4*n)*‖G‖^2*∏ i, r i/(m+r i)^2‖
  have W0 := hm.trans_le (rest_bounds hm u z.2).1
  change 0<W at W0
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    norm_smul,mul_pow,←mul_assoc]
  apply (mul_le_mul_of_nonneg_left R2 (by positivity)).trans_eq
  simp only [div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib,
    Finset.prod_pow,mul_pow,←pow_mul, inv_pow]
  dsimp only [W]
  ring_nf

local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

@[fun_prop] private theorem measurable_slash : Measurable diracSlash := by unfold diracSlash; fun_prop

@[fun_prop] private theorem measurable_massCoordinates (m : ℝ) : Measurable (thinSpatialPoint m) := by
  apply Continuous.measurable
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  exact Fin.cases continuous_const (fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j) i

@[fun_prop] private theorem measurable_spin : Measurable (NextOpticalRadial.spinCoefficients 0 1) := by
  have eq : NextOpticalRadial.spinCoefficients 0 1 = fun v : UnitVector Spatial => thinSpatialPoint 0 v.val := by
    funext v
    simp [NextOpticalRadial.spinCoefficients,thinSpatialPoint]
  rw [eq]
  exact (measurable_massCoordinates 0).comp measurable_subtype_coe

@[fun_prop] private theorem measurable_pole {E : Type*} [NormedAddCommGroup E] (plane : Plane E)
    (ε : Evolution) (h : Option Height) (c : Bool) : Measurable (pole plane ε h c) := by
  cases h with
  | none => exact Complex.measurable_ofReal.inv
  | some η =>
    change Measurable (fun D : ℝ => pole plane ε (some η) c D)
    cases c <;> simp [pole,plane.pole_inverse_complex,directed] <;> fun_prop

theorem measurable_cut (F : Ball → ℂ) (hF : Measurable F) (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E)
    (ε : Evolution) (h : Option Height) (c : Bool) {m : ℝ} (hm : 0<m)
    (L : ℝ) (d : UnitVector Ball) : Measurable (cutWith F Q (n:=n) plane ε h c m L d) := by
  let u := fun z : Directions n × (Fin n → ℝ) => z.1.1
  let v := fun z : Directions n × (Fin n → ℝ) => z.1.2
  let r := fun (z : Directions n × (Fin n → ℝ)) i => |z.2 i|
  let p := fun z : Directions n × (Fin n → ℝ) => -(∑ i, r z i • (u z i).val)
  have hP : Measurable p := by dsimp [p,r,u]; fun_prop
  have leg (S : Finset (Fin n)) (i : Fin n) : Measurable (fun z => treeLeg plane ε h c m
      (p z) (r z) (u z) (v z) S i) := by
    unfold treeLeg virtuality chargedEnergy
    dsimp only
    dsimp [r,u,v]
    fun_prop
  have word (σ : Equiv.Perm (Fin n)) : Measurable (fun z => treeWord plane ε h c m
      (p z) (r z) (u z) (v z) σ) := by
    let A := fun j z => treeLeg plane ε h c m (p z) (r z) (u z) (v z) ((Finset.Iic j).map σ.toEmbedding) (σ j)
    have hl (l : List (Fin n)) : Measurable (fun z => (l.map (fun j => A j z)).prod) := by
      induction l with
      | nil => exact measurable_const
      | cons j l ih => exact (leg _ _).mul ih
    simpa only [treeWord,List.map_reverse,List.map_ofFn,Function.comp_def] using
      hl (List.ofFn (fun i : Fin n => i)).reverse
  have bp : Measurable (fun z => seaEnergyBand true m (p z)) := by
    have hc := (coefficients_continuous (τ:=0) hm).measurable.comp hP
    unfold seaEnergyBand projector
    simp only [if_true]
    fun_prop
  have row : Measurable (fun z => treeRow Q plane ε h c m (p z) (r z) (u z) (v z)) :=
    (measurable_const.mul (Finset.measurable_sum _ (fun σ _ => word σ))).mul bp
  change Measurable (fun z : Directions n × (Fin n → ℝ) => (∏ i, r z i) * ‖F ((L^2*((chargedEnergy m (p z)+∑ i, r z i)^2-m^2)) • d.val) •
      treeRow Q plane ε h c m (p z) (r z) (u z) (v z)‖^2)
  dsimp only [chargedEnergy]
  have hr (i) : Measurable (fun z : Directions n × (Fin n → ℝ) => r z i) := by dsimp [r]; fun_prop
  fun_prop

/-- The entire permutation sum, including external rest and moving spin
projections, has an integrable squared norm with all real photon measures
and IR tests. Finite angular laws include physical unit transverse
polarization choices and their spin sums. The bound works for either
character, the boundary value, and every positive vectorial pole height. -/
theorem treeCut_integrable (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E)
    (ε : Evolution) (h : Option Height) (c : Bool) {m L : ℝ} (hm : 0<m) (hL : 0<L)
    (d : UnitVector Ball) (μ : Measure (Directions n)) [IsFiniteMeasure μ] :
    Integrable (treeCut Q plane ε h c m L d) (μ.prod volume) := by
  obtain ⟨C,_,hB⟩ := testedBudget_bound hm hL n d
  let K := ((n.factorial:ℝ)*3^n)^2
  apply (((envelope_integrable n).const_mul (K*C)).comp_snd μ).mono'
    (measurable_cut mark mark_continuous.measurable Q plane ε h c hm L d).aestronglyMeasurable
  apply ae_of_all _
  intro z
  have b := (cut_le_budget mark Q plane ε h c hm L d z).trans
    (mul_le_mul_of_nonneg_left (hB z.1.1 z.2) (sq_nonneg _))
  simpa only [mul_assoc,K,Function.comp_apply] using b

open Filter
open scoped Topology

private theorem pole_limit {E : Type*} [NormedAddCommGroup E] (plane : Plane E) (ε : Evolution)
    (h : ℕ → Height) (hl : Tendsto (fun j => (h j : ℝ)) atTop (𝓝 0)) (c : Bool)
    {D : ℝ} (hD : 0<D) :
    Tendsto (fun j => pole plane ε (some (h j)) c D) atTop (𝓝 (pole plane ε none c D)) := by
  have lt : Tendsto (fun j => (((plane.eta ε*(h j:ℝ):ℝ):ℂ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hl.const_mul (plane.eta ε))
  have la : Tendsto (fun j => (D:ℂ)+Complex.I*↑(plane.eta ε*(h j:ℝ))) atTop (𝓝 (D:ℂ)) := by
    simpa using ((lt.const_mul Complex.I).const_add (D:ℂ))
  have li := la.inv₀ (Complex.ofReal_ne_zero.mpr hD.ne')
  cases c
  · simpa [pole,plane.pole_inverse_complex,directed] using li.star
  · simpa [pole,plane.pole_inverse_complex,directed] using li

theorem cut_limit (F : Ball → ℂ) (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E)
    (ε : Evolution) (h : ℕ → Height) (hl : Tendsto (fun j => (h j : ℝ)) atTop (𝓝 0))
    (c : Bool) {m : ℝ} (hm : 0<m) (L : ℝ) (d : UnitVector Ball)
    (z : Directions n × (Fin n → ℝ)) :
    Tendsto (fun j => cutWith F Q plane ε (some (h j)) c m L d z) atTop
      (𝓝 (cutWith F Q plane ε none c m L d z)) := by
  let u := z.1.1
  let v := z.1.2
  let r := fun i => |z.2 i|
  let p := -(∑ i, r i • (u i).val)
  by_cases hz : (∏ i, r i)=0
  · simpa only [cutWith,show (∏ i, |z.2 i|)=0 from hz,zero_mul] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  have ri (i) : 0<r i := (abs_nonneg _).lt_of_ne' (by
    intro hi
    exact hz (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  have w0 : 0<totalEnergy m p r := hm.trans_le (rest_bounds hm u z.2).1
  have leg (S : Finset (Fin n)) (i) (hi : i∈S) : Tendsto
      (fun j => treeLeg plane ε (some (h j)) c m p r u v S i) atTop
      (𝓝 (treeLeg plane ε none c m p r u v S i)) := by
    have sumpos : 0 < ∑ k ∈ S, r k := (ri i).trans_le
      (Finset.single_le_sum (fun k (_ : k∈S) => (ri k).le) hi)
    have dp := (mul_pos (div_pos (sq_pos_of_pos hm) w0) sumpos).trans_le
      (subset_virtuality hm p r (fun k => (ri k).le) u S)
    exact ((pole_limit plane ε h hl c dp).const_mul _).smul tendsto_const_nhds
  have word (σ : Equiv.Perm (Fin n)) : Tendsto
      (fun j => treeWord plane ε (some (h j)) c m p r u v σ) atTop
      (𝓝 (treeWord plane ε none c m p r u v σ)) := by
    let A := fun ht j => treeLeg plane ε ht c m p r u v ((Finset.Iic j).map σ.toEmbedding) (σ j)
    have hlst (l : List (Fin n)) : Tendsto (fun j => (l.map (A (some (h j)))).prod) atTop
        (𝓝 ((l.map (A none)).prod)) := by
      induction l with
      | nil => exact tendsto_const_nhds
      | cons j l ih =>
        apply (leg ((Finset.Iic j).map σ.toEmbedding) (σ j)
          (Finset.mem_map.mpr ⟨j,Finset.mem_Iic.mpr le_rfl,rfl⟩)).mul ih
    simpa only [treeWord,List.map_reverse,List.map_ofFn,Function.comp_def] using
      hlst (List.ofFn (fun i : Fin n => i)).reverse
  have row : Tendsto (fun j => treeRow Q plane ε (some (h j)) c m p r u v) atTop
      (𝓝 (treeRow Q plane ε none c m p r u v)) :=
    ((tendsto_finset_sum Finset.univ fun σ _ => word σ).const_mul _).mul_const _
  exact (((tendsto_const_nhds.smul row).norm.pow 2).const_mul _)

/-- Both characters of the vectorial pole prescription can be taken to their
boundary inside the exclusive cut, jointly over every photon momentum. -/
theorem integrated_treeCut_boundary (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E)
    (ε : Evolution) (h : ℕ → Height) (hl : Tendsto (fun j => (h j : ℝ)) atTop (𝓝 0))
    (c : Bool) {m L : ℝ} (hm : 0<m) (hL : 0<L)
    (d : UnitVector Ball) (μ : Measure (Directions n)) [IsFiniteMeasure μ]
    (s : Set (Directions n × (Fin n → ℝ))) :
    Tendsto (fun j => ∫ z in s, treeCut Q plane ε (some (h j)) c m L d z ∂μ.prod volume) atTop
      (𝓝 (∫ z in s, treeCut Q plane ε none c m L d z ∂μ.prod volume)) := by
  obtain ⟨C,_,hB⟩ := testedBudget_bound hm hL n d
  let K := ((n.factorial:ℝ)*3^n)^2
  apply tendsto_integral_of_dominated_convergence (fun z => (K*C)*envelope z.2)
    (fun j => (measurable_cut mark mark_continuous.measurable Q plane ε (some (h j)) c hm L d).aestronglyMeasurable)
    (((envelope_integrable n).const_mul (K*C)).comp_snd μ).integrableOn
  · exact fun j => ae_of_all _ fun z => by
      simpa only [mul_assoc,K] using (cut_le_budget mark Q plane ε (some (h j)) c hm L d z).trans
        (mul_le_mul_of_nonneg_left (hB z.1.1 z.2) (sq_nonneg _))
  · exact ae_of_all _ (cut_limit mark Q plane ε h hl c hm L d)

end UV.OpenRadiativeMany

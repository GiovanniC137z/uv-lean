import UV.ContinueRetainedFacesPhysical
import UV.ContinueRetainedGaussianMomentTransport

/-! A single common width and a rotating unnormalized seam in the three
independent displacements of the two-block source. -/
noncomputable section
namespace UV.MovingGaussianSeam
open Matrix Real MeasureTheory Set
open scoped Matrix ENNReal

def seam (θ : ℝ) : Matrix (Fin 1) (Fin 3) ℝ :=
  let a := cos θ / sqrt 2
  let b := sin θ / sqrt 3
  !![a+b, b, b-a]

def scores (σ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![1,-1,0; 0,σ,-σ]

theorem seam_variance (t θ : ℝ) :
    retainedGram (fun _ => t) (seam θ) = Matrix.diagonal (fun _ => t) := by
  have ha : 2*(cos θ / sqrt 2)^2 = cos θ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hb : 3*(sin θ / sqrt 3)^2 = sin θ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  ext i j
  fin_cases i; fin_cases j
  simp [retainedGram,seam,Matrix.mul_apply,Fin.sum_univ_three]
  linear_combination t * ha + t * hb + t * Real.sin_sq_add_cos_sq θ

private theorem score_gram (t σ : ℝ) (hσ : σ^2=1) :
    retainedGram (fun _ => t) (scores σ) = !![2*t,-σ*t; -σ*t,2*t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scores,retainedGram,Matrix.mul_apply,Fin.sum_univ_three]
  all_goals ring_nf
  all_goals simp [hσ]

private theorem seam_cross (t σ θ : ℝ) :
    retainedCross (fun _ => t) (seam θ) (scores σ) =
      !![t*(cos θ/sqrt 2), σ*t*(cos θ/sqrt 2)] := by
  ext i j
  fin_cases i; fin_cases j <;>
    simp [retainedCross,seam,scores,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

def loopCovariance (t θ σ : ℝ) := retainedSchur (fun _ => t) (seam θ) (scores σ)

private def twoMode (a b σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(a+b)/2, σ*(a-b)/2; σ*(a-b)/2, (a+b)/2]

theorem loop_covariance_matrix {t : ℝ} (ht : 0 < t) (θ σ : ℝ) (hσ : σ^2=1) :
    loopCovariance t θ σ = twoMode (t*sin θ^2) (3*t) σ := by
  have hi : (diagonal (fun _ : Fin 1 => t))⁻¹ = diagonal (fun _ => t⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [ht.ne']
  rw [loopCovariance, retainedSchur, score_gram t σ hσ, seam_variance, seam_cross, hi]
  have hc : cos θ^2 = 1 - sin θ^2 := by linarith [Real.sin_sq_add_cos_sq θ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoMode,Matrix.mul_apply] <;>
    field_simp [ht.ne',Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)] <;>
    ring_nf <;> simp [hσ,hc,Real.sq_sqrt] <;> ring

/-- Opposite orientations have the same spectrum. The two independent
directions are (1,σ) and (1,−σ), and remain explicit at a zero angle. -/
theorem loop_covariance_eigenvectors {t : ℝ} (ht : 0<t) (θ σ : ℝ) (hσ : σ^2=1) :
    (loopCovariance t θ σ).mulVec ![1,σ] = (t*sin θ^2) • ![1,σ] ∧
    (loopCovariance t θ σ).mulVec ![1,-σ] = (3*t) • ![1,-σ] := by
  rw [loop_covariance_matrix ht θ σ hσ]
  obtain H|H := sq_eq_one_iff.mp hσ <;> subst σ <;>
    constructor <;> ext i <;> fin_cases i <;>
    simp [twoMode, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem covariance_det (a b σ : ℝ) (hσ : σ^2=1) :
    (twoMode a b σ).det = a*b := by
  rw [twoMode,Matrix.det_fin_two_of]
  linear_combination -(a-b)^2/4 * hσ

private theorem covariance_trace_inv {a b : ℝ} (ha : 0<a) (hb : 0<b) (σ : ℝ) (hσ : σ^2=1) :
    (twoMode a b σ)⁻¹.trace = a⁻¹ + b⁻¹ := by
  rw [Matrix.inv_def,covariance_det _ _ _ hσ, twoMode,Matrix.adjugate_fin_two_of]
  simp [Matrix.trace,Fin.sum_univ_two]
  field_simp
  ring

private theorem exact_gaussian_data {t θ σ : ℝ} (ht : 0<t) (hs : 0<sin θ) (hσ : σ^2=1) :
    ∃ (_hC : (seam θ).rank = Fintype.card (Fin 1))
      (_hM : (fromRows (seam θ) (scores σ)).rank = Fintype.card (Fin 1) + Fintype.card (Fin 2)),
      retainedK0 (fun _ => t) (seam θ) (scores σ) =
        ENNReal.ofReal ((((2*Real.pi)^6*9)⁻¹) * (t^6*(sin θ)^4)⁻¹) ∧
      (loopCovariance t θ σ)⁻¹.trace = (t*(sin θ)^2)⁻¹ + (3*t)⁻¹ := by
  have hC := (retainedGram_posDef_iff_rank (fun _ => t) (fun _ => ht) (seam θ)).mp (by
    rw [seam_variance]
    exact Matrix.PosDef.diagonal (fun _ => ht))
  have ha : 0 < t*(sin θ)^2 := by positivity
  have hb : 0 < 3*t := by positivity
  have hQ := loop_covariance_matrix ht θ σ hσ
  have hdet : (retainedSchur (fun _ => t) (seam θ) (scores σ)).det = (t*sin θ^2)*(3*t) := by
    change (loopCovariance t θ σ).det = _
    rw [hQ,covariance_det _ _ _ hσ]
  have hM := (retainedSchur_posDef_iff_rank _ (fun _ => ht) (seam θ) (scores σ) hC).mp (by
    rw [(retainedSchur_posSemidef _ (fun _ => ht) (seam θ) (scores σ) hC).posDef_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]
    exact (mul_pos ha hb).ne')
  refine ⟨hC, hM, ?_, ?_⟩
  · rw [retainedK0_eq _ (fun _ => ht) _ _ hC hM, ← retainedSchur_det _ (fun _ => ht) _ _ hC,
      hdet,seam_variance]
    simp only [Fintype.card_fin, Matrix.det_diagonal, Fin.prod_univ_one]
    congr 1
    ring
  · rw [hQ,covariance_trace_inv ha hb σ hσ]

private theorem cost_factor {t s : ℝ} (ht : 0<t) (hs : 0<s) (h : ℝ) :
    (t^6*s^4)⁻¹ * ((t*s^2)⁻¹)^h = t^(-6-h) * s^(-4-2*h) := by
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow]
  ring

/-- Uniform inequalities for the four-dimensional delta-sewn polynomial moment.
The constants can be chosen independently of the positive width, seam angle and orientation. -/
theorem weighted_cost (h : ℝ) (hh : 0≤h) :
    ∃ lo hi : ℝ≥0∞, 0<lo ∧ hi<∞ ∧ ∀ {t θ σ : ℝ}, 0<t → t≤1 → 0<sin θ → σ^2=1 →
      let k := retainedK h (fun _ => t) (seam θ) (scores σ)
      let g := ENNReal.ofReal (t^(-6-h) * (sin θ)^(-4-2*h))
      lo*g ≤ k ∧ k ≤ hi*g := by
  obtain ⟨lo,hi,hlo,hhi,hb⟩ := retainedK_comparison (E:=Fin 3) (S:=Fin 1) (L:=Fin 2) h hh
  let κ : ℝ := ((2*Real.pi)^6*9)⁻¹
  have hκ : 0<κ := by dsimp [κ]; positivity
  refine ⟨lo*ENNReal.ofReal κ, hi*ENNReal.ofReal (κ*3^h),
    ENNReal.mul_pos hlo.ne' (ENNReal.ofReal_pos.mpr hκ).ne', ENNReal.mul_lt_top hhi ENNReal.ofReal_lt_top, ?_⟩
  intro t θ σ ht ht1 hs hσ
  obtain ⟨hC,hM,hzero,htrace⟩ := exact_gaussian_data ht hs hσ
  have hc := hb _ (fun _ => ht) _ _ hC hM
  rw [← retainedSchur_trace_inv_cofactor _ (fun _ => ht) _ _ hC hM,
    ← loopCovariance, htrace, hzero] at hc
  let x := (t*sin θ^2)⁻¹
  have hss : sin θ^2 ≤ 1 := by nlinarith [Real.sin_le_one θ]
  have hp : 0 < t*sin θ^2 := by positivity
  have hx : 1 ≤ x := (one_le_inv₀ hp).mpr ((mul_le_of_le_one_right ht.le hss).trans ht1)
  have hinv : (3*t)⁻¹ ≤ x := inv_anti₀ hp (by nlinarith [mul_le_of_le_one_right ht.le hss])
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hl : x^h ≤ (1+(x+(3*t)⁻¹))^h := Real.rpow_le_rpow hx0.le (by linarith [show 0 ≤ (3*t)⁻¹ by positivity]) hh
  have hu : (1+(x+(3*t)⁻¹))^h ≤ 3^h*x^h := by
    rw [← Real.mul_rpow (by norm_num : 0≤(3:ℝ)) hx0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hh
  have hf := cost_factor ht hs h
  change (t^6*sin θ^4)⁻¹*x^h = _ at hf
  constructor
  · apply le_trans ?_ hc.1
    rw [mul_assoc, ← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_mul (by positivity), ← hf]
    apply mul_le_mul_left'
    apply ENNReal.ofReal_le_ofReal
    dsimp [κ]
    dsimp [x] at hl hu ⊢
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ ((2*Real.pi)^6*9)⁻¹ * (t^6*sin θ^4)⁻¹ by positivity)]
  · apply hc.2.trans
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← hf]
    apply mul_le_mul_left'
    apply ENNReal.ofReal_le_ofReal
    dsimp [κ]
    dsimp [x] at hl hu ⊢
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ ((2*Real.pi)^6*9)⁻¹ * (t^6*sin θ^4)⁻¹ by positivity)]

private theorem scaled_power {t v : ℝ} (ht : 0<t) (hv : 0<v) (β h δ p : ℝ) :
    t^(β-1) * (t^(-6-h) * (v*t^δ)^p) = v^p * t^(β-1+(-6-h)+δ*p) := by
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  ring

set_option maxHeartbeats 700000 in
/-- With the seam angle and remaining density comparable to the indicated powers
on a sufficiently small interval, the strict threshold includes both angular loss
and the unnormalized delta density. Equality is on the divergent side. -/
theorem width_endpoint {r β h δ σ : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hh : 0≤h) (_hδ : 0≤δ) (hσ : σ^2=1) (θ : ℝ → ℝ) (ρ : ℝ → ℝ≥0∞)
    {a A d D : ℝ} (ha : 0<a) (hA : 0<A) (hd : 0<d) (hD : 0<D)
    (hangle : ∀ t ∈ Ioo 0 r, a*t^δ ≤ sin (θ t) ∧ sin (θ t) ≤ A*t^δ)
    (hdensity : ∀ t ∈ Ioo 0 r,
      ENNReal.ofReal (d*t^(β-1)) ≤ ρ t ∧ ρ t ≤ ENNReal.ofReal (D*t^(β-1))) :
    (∫⁻ t in Ioo 0 r, ρ t * retainedK h (fun _ => t) (seam (θ t)) (scores σ)) < ∞ ↔
      6+h+(4+2*h)*δ < β := by
  obtain ⟨lo,hi,hlo,hhi,hcost⟩ := weighted_cost h hh
  let p := -4-2*h
  let q := β-1+(-6-h)+δ*p
  have hp : p ≤ 0 := by dsimp [p]; linarith
  let g := fun t : ℝ => ENNReal.ofReal (t^q)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 r)
  let L := d*A^p
  let U := D*a^p
  have hL : 0<L := by dsimp [L]; positivity
  have hU : 0<U := by dsimp [U]; positivity
  have hb : ∀ᵐ t ∂μ,
      (lo * ENNReal.ofReal L) * g t ≤ ρ t * retainedK h (fun _ => t) (seam (θ t)) (scores σ) ∧
      ρ t * retainedK h (fun _ => t) (seam (θ t)) (scores σ) ≤ (hi * ENNReal.ofReal U) * g t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 r))] with t ht
    obtain ⟨hl,hu⟩ := hangle t ht
    have ht0 := ht.1
    have hs := lt_of_lt_of_le (show 0<a*t^δ by positivity) hl
    obtain ⟨hk,hk'⟩ := hcost ht0 (ht.2.le.trans hr1) hs hσ
    obtain ⟨hρ,hρ'⟩ := hdensity t ht
    let b := t^(-6-h)
    have hb0 : 0 < b := Real.rpow_pos_of_pos ht0 _
    have h1 : L*t^q ≤ d*t^(β-1) * (b*sin (θ t)^p) := by
      have he := scaled_power ht0 hA β h δ p
      have hm := Real.rpow_le_rpow_of_nonpos hs hu hp
      calc
        _ = d * (t^(β-1)*(b*(A*t^δ)^p)) := by rw [he]; dsimp [L,q]; ring
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hm hb0.le) (Real.rpow_nonneg ht0.le _)) hd.le
    have h2 : D*t^(β-1) * (b*sin (θ t)^p) ≤ U*t^q := by
      have he := scaled_power ht0 ha β h δ p
      have hm := Real.rpow_le_rpow_of_nonpos (show 0<a*t^δ by positivity) hl hp
      calc
        _ ≤ D * (t^(β-1)*(b*(a*t^δ)^p)) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hm hb0.le) (Real.rpow_nonneg ht0.le _)) hD.le
        _ = _ := by rw [he]; dsimp [U,q]; ring
    constructor
    · apply le_trans ?_ (mul_le_mul' hρ hk)
      dsimp only [g]
      rw [mul_assoc, ← ENNReal.ofReal_mul hL.le]
      calc
        _ ≤ lo * ENNReal.ofReal (d*t^(β-1)*(b*sin (θ t)^p)) :=
          mul_le_mul_left' (ENNReal.ofReal_le_ofReal h1) _
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; dsimp [p,b]; ac_rfl
    · apply (mul_le_mul' hρ' hk').trans
      dsimp only [g]
      rw [mul_assoc, ← ENNReal.ofReal_mul hU.le]
      calc
        _ = hi * ENNReal.ofReal (D*t^(β-1)*(b*sin (θ t)^p)) := by
          rw [ENNReal.ofReal_mul (p:=D*t^(β-1)) (q:=b*sin (θ t)^p) (by positivity)]; dsimp [p,b]; ac_rfl
        _ ≤ _ := mul_le_mul_left' (ENNReal.ofReal_le_ofReal h2) _
  have hbounds : lo ≤ hi := by
    obtain ⟨hl,hu⟩ := hcost (t:=1) (θ:=Real.pi/2) (σ:=σ) zero_lt_one le_rfl (by simp) hσ
    simpa using hl.trans hu
  rw [retainedIntegral_comparable μ _ g _ _ (mul_ne_zero hlo.ne' (ENNReal.ofReal_pos.mpr hL).ne')
    (ENNReal.mul_ne_top (hbounds.trans_lt hhi).ne ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top hhi.ne ENNReal.ofReal_ne_top) hb]
  have hg : 0 ≤ᵐ[μ] (fun t : ℝ => t^q) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 r))] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hI : (∫⁻ t, ENNReal.ofReal (t^q) ∂μ) < ∞ ↔ IntegrableOn (fun t : ℝ => t^q) (Ioo 0 r) :=
    lt_top_iff_ne_top.trans (lintegral_ofReal_ne_top_iff_integrable
      (f:=fun t : ℝ => t^q) (measurable_id.pow_const q).aestronglyMeasurable hg)
  have hP : IntegrableOn (fun t : ℝ => t^q) (Ioo 0 r) ↔ -1<q :=
    intervalIntegral.integrableOn_Ioo_rpow_iff hr
  refine (hI.trans hP).trans ?_
  dsimp [q,p]
  constructor <;> intro he <;> linarith only [he]


end UV.MovingGaussianSeam

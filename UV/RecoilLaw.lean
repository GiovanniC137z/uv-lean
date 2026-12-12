import UV.RevisionGaussExchange

/-! Energy and projection bounds for the entire normal spectral law.
The input is the second centered moment of H in the specified vector.
No truncation of its spectrum is used. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.Recoil

structure Law (μ : Measure ℝ) (t I : ℝ) : Prop where
  support : ∀ᵐ x ∂μ, 0 ≤ x
  second : Integrable (fun x => (x-t^2)^2) μ
  variance : (∫ x, (x-t^2)^2 ∂μ) = t^2*I

def energy (r s L x : ℝ) := √(r^2+(√s+√x/L)^2)

theorem opening {r s L : ℝ} (hs : 0 ≤ s) (hL : 0<L) (x : ℝ) :
    √(r^2+s) ≤ energy r s L x ∧ √x/L ≤ energy r s L x ∧
    energy r s L x ≤ |r|+√s+√x/L := by
  have hp : 0≤√x/L := by positivity
  have hq := sqrt_nonneg s
  unfold energy
  refine ⟨sqrt_le_sqrt (by nlinarith [sq_sqrt hs]),?_,?_⟩
  · nlinarith [sqrt_nonneg (r^2+(√s+√x/L)^2),
      sq_sqrt (by positivity : 0≤r^2+(√s+√x/L)^2)]
  · apply (sqrt_le_iff).2
    exact ⟨by positivity,by nlinarith [sq_abs r,abs_nonneg r]⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {t I : ℝ}

theorem deviation (law : Law μ t I) (ht : 0<t) :
    Integrable (fun x => |√x-t|) μ ∧
    (∫ x, |√x-t| ∂μ) ≤ t⁻¹ * (∫ x, |x-t^2| ∂μ) ∧
    t⁻¹ * (∫ x, |x-t^2| ∂μ) ≤ √I := by
  have hi : Integrable (fun x => |x-t^2|) μ := by
    apply Integrable.mono' (law.second.add (integrable_const (1:ℝ))) (by fun_prop)
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_abs,Pi.add_apply]
    nlinarith [sq_abs (x-t^2)]
  let M := ∫ x, |x-t^2| ∂μ
  have hv : M^2 ≤ t^2*I := by
    have hw := integral_mono (hi.const_mul (2*M)) (law.second.add (integrable_const (M^2)))
      (show (fun x => 2*M*|x-t^2|) ≤ (fun x => (x-t^2)^2) + (fun _ => M^2) from
        fun x => by simp only [Pi.add_apply]; nlinarith [sq_abs (x-t^2),sq_nonneg (M-|x-t^2|)])
    simp only [Pi.add_apply] at hw
    rw [integral_add law.second (integrable_const _),integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,
      integral_const_mul,law.variance] at hw
    change 2*M*M ≤ t^2*I+M^2 at hw
    linarith
  have bd : ∀ᵐ x ∂μ, |√x-t| ≤ t⁻¹ * |x-t^2| := by
    filter_upwards [law.support] with x hx
    rw [le_inv_mul_iff₀ ht,show x-t^2=(√x+t)*(√x-t) by nlinarith [sq_sqrt hx],
      abs_mul,abs_of_nonneg (by positivity : 0≤√x+t)]
    exact mul_le_mul_of_nonneg_right (by simp) (abs_nonneg _)
  have hd : Integrable (fun x => |√x-t|) μ := by
    apply Integrable.mono' (hi.const_mul t⁻¹) (by fun_prop)
    simpa [Real.norm_eq_abs] using bd
  refine ⟨hd,?_,?_⟩
  · rw [←integral_const_mul]
    exact integral_mono_ae hd (hi.const_mul _) bd
  · apply le_sqrt_of_sq_le
    rw [mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)]
    exact hv

theorem mean_bound {r s L : ℝ} (law : Law μ t I) (ht : 0<t) (hs : 0≤s) (hL : 0<L) :
    Integrable (energy r s L) μ ∧
    (t-√I)/L ≤ ∫ x, energy r s L x ∂μ := by
  obtain ⟨hi,ha,hb⟩ := deviation law ht
  have he : Integrable (energy r s L) μ := by
    apply Integrable.mono' ((integrable_const (|r|+√s) (μ:=μ)).add
      ((hi.add (integrable_const t)).div_const L)) (by unfold energy;fun_prop)
    filter_upwards with x
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (show 0 ≤ energy r s L x from sqrt_nonneg _)]
    exact (opening hs hL x).2.2.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (show √x ≤ |√x-t|+t by linarith [le_abs_self (√x-t)]) hL.le))
  refine ⟨he,?_⟩
  have h := integral_mono (((integrable_const t).sub hi).div_const L) he
    (fun x => (div_le_div_of_nonneg_right (show t-|√x-t| ≤ √x by linarith [neg_le_abs (√x-t)]) hL.le).trans
      (opening hs hL x).2.1)
  simp only [Pi.sub_apply] at h
  rw [integral_div,integral_sub (integrable_const _) hi,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  exact le_trans (div_le_div_of_nonneg_right (by linarith) hL.le) h

theorem no_fixed_point {r s L : ℝ} (law : Law μ t I) (ht : 0<t) (hs : 0≤s) (hL : 0<L)
    (hu : max 1 (√I) < L*r) :
    t ≠ L^2*r*(r+∫ x, energy r s L x ∂μ) := by
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hu
  have h := (div_le_iff₀ hL).mp (mean_bound (r:=r) law ht hs hL).2
  intro he
  nlinarith only [he,mul_le_mul_of_nonneg_left h (show 0≤L*r by linarith),
    mul_pos (show 0<L*r by linarith) (sub_pos.mpr h2),mul_lt_mul_of_pos_right h1 ht]


theorem variance_event (law : Law μ t I) {A : Set ℝ} (hA : MeasurableSet A) {d : ℝ}
    (hd : 0<d) (h : ∀ x ∈ A, d ≤ t^2-x) :
    μ.real A * d^2 ≤ t^2*I := by
  have p : (∫ x, A.indicator (fun _ => d^2) x ∂μ) ≤ ∫ x, (x-t^2)^2 ∂μ := by
    apply integral_mono ((integrable_const _).indicator hA) law.second
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      nlinarith [h x hx]
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  rwa [integral_indicator hA,setIntegral_const,smul_eq_mul,law.variance] at p

theorem low_mass (law : Law μ t I) (ht : 0<t) :
    μ.real (Iio (t^2/2)) ≤ 4*I/t^2 := by
  have h := variance_event law measurableSet_Iio (by positivity : 0<t^2/2)
    (fun x (hx : x < t^2/2) => by linarith)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  linarith

theorem projection {u x : ℝ} (law : Law μ t I) (hu : 2≤u) (hx : 0≤x)
    (hp : u*(u+√x) ≤ t) :
    μ.real {x} ≤ I/((1-(u^2)⁻¹)^2*u^2*(u+√x)^2) := by
  have h : 0<u := by linarith
  have ht : 0<t := lt_of_lt_of_le (by positivity) hp
  have hd : 0<1-(u^2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))
  have hd' : (1-(u^2)⁻¹)*t^2 ≤ t^2-x := by
    rw [sub_mul,one_mul,sub_le_sub_iff_left,le_inv_mul_iff₀ (by positivity)]
    have h' : u*√x ≤ t := by nlinarith
    have := pow_le_pow_left₀ (by positivity) h' 2
    rwa [mul_pow,sq_sqrt hx] at this
  have v := variance_event law (measurableSet_singleton x)
    (by positivity : 0<(1-(u^2)⁻¹)*t^2) (by rintro y rfl; exact hd')
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  apply le_trans _ v
  have hv := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow] at hv
  have hq := mul_le_mul_of_nonneg_left hv
    (show 0≤t^2*μ.real {x}*(1-(u^2)⁻¹)^2 by positivity)
  linarith

theorem inclusive {r s L : ℝ} (law : Law μ t I) (ht : 0<t) (hr : 0<r)
    (hs : 0≤s) (hL : 0<L) :
    let w := √(r^2+s)
    let f := fun x => 1/(r+energy r s L x)
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 1/(r+w) ∧
    (∫ x, f x ∂μ) ≤ 4*I/(t^2*(r+w))+√2*L/t := by
  intro w f
  have hw : 0≤w := sqrt_nonneg _
  have bound (x) : f x ≤ 1/(r+w) := by
    exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl (opening hs hL x).1)
  have hi : Integrable f μ := by
    apply Integrable.mono' (integrable_const (1/(r+w))) (by apply Continuous.aestronglyMeasurable; unfold f energy; fun_prop (disch:=intros; positivity))
    filter_upwards with x
    rw [Real.norm_of_nonneg (by unfold f energy;positivity : 0≤f x)]
    exact bound x
  refine ⟨hi,by simpa using integral_mono hi (integrable_const _) bound,?_⟩
  have hj := (integrable_const (1/(r+w)) (μ:=μ)).indicator (measurableSet_Iio (a:=t^2/2))
  have bd : (∫ x, f x ∂μ) ≤
      ∫ x, (Iio (t^2/2)).indicator (fun _ => 1/(r+w)) x + √2*L/t ∂μ := by
    apply integral_mono hi (hj.add (integrable_const _))
    intro x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ Iio (t^2/2)
    · rw [indicator_of_mem hx]
      exact le_add_of_le_of_nonneg (bound x) (by positivity)
    rw [indicator_of_notMem hx,zero_add]
    have hx' : t^2/2 ≤ x := le_of_not_gt hx
    have hp : t ≤ √2*√x := by
      have q : (√2*√x)^2 = 2*x := by
        rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt (by nlinarith)]
      nlinarith [show 0 ≤ √2*√x by positivity]
    have he := (opening (r:=r) hs hL x).2.1
    have he' := (div_le_iff₀ hL).mp he
    unfold f
    rw [div_le_div_iff₀ (by unfold energy; positivity) ht]
    nlinarith [mul_le_mul_of_nonneg_left he' (sqrt_nonneg 2),
      show 0 < √2*L*r by positivity]
  rw [integral_add hj (integrable_const _),integral_indicator measurableSet_Iio,
    setIntegral_const,smul_eq_mul,integral_const,show μ.real univ = 1 by simp,one_smul] at bd
  apply bd.trans
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_right (low_mass law ht) (by positivity : 0≤1/(r+w))).trans_eq (by field_simp)



/-- The atom mass in the spectral law is the squared norm of the
individual spectral projection of the unit vector at that phase. -/
theorem outgoing {r L s x : ℝ} (hr : 0<r) (hL : 0<L) (hs : 0≤s) (hx : 0≤x)
    (hu : 2≤L*r) (law : Law μ (L^2*r*(r+energy r s L x)) I) :
    μ.real {x} ≤ I/((1-((L*r)^2)⁻¹)^2*(L*r)^2*(L*r+√x)^2) := by
  refine projection law hu hx ?_
  have hp := (div_le_iff₀ hL).mp (opening (r:=r) hs hL x).2.1
  nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤L*r by positivity)]


end UV.Recoil

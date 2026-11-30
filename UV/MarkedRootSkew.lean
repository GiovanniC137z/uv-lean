import UV.MarkedRootLattice

/-! Gaussian heat traces in triangular reciprocal coordinates on a single
Euclidean carrier. A shift in any row may depend on all the previously
summed integer coordinates. This includes real shears and flat holonomy. -/
noncomputable section
open MeasureTheory Real Set UV.ContinueNormalHolonomy
namespace UV.MarkedRoot

structure Row where
  spacing : ℝ
  positive : 0<spacing
  shift : List ℤ → ℝ

private def kernel (R : Row) (h : List ℤ) (t : ℝ) (n : ℤ) :=
  exp (-(t*R.spacing^2)*((n:ℝ)-R.shift h)^2)

private def scale (R : Row) (t : ℝ) := sqrt (π/t)/R.spacing

private theorem scale_pos (R : Row) {t : ℝ} (ht : 0<t) : 0<scale R t :=
  div_pos (sqrt_pos.mpr (div_pos pi_pos ht)) R.positive

private theorem mass {R : Row} (h : List ℤ) {t : ℝ} (ht : 0<t) :
    Integrable (kernel R h t) Measure.count ∧
      (∫ n,kernel R h t n ∂Measure.count)=normalTheta (t*R.spacing^2) (R.shift h) := by
  have hs := shifted_summable (mul_pos ht (sq_pos_of_pos R.positive)) (R.shift h)
  have hi : Integrable (kernel R h t) Measure.count := integrable_count_iff.mpr
    (by simpa only [kernel,Real.norm_of_nonneg (exp_pos _).le] using hs)
  exact ⟨hi,by rw [integral_countable' hi];simp [Measure.real,kernel,normalTheta]⟩

/-- Each new integer is added to the history before evaluating the next
row, so the four summations can represent a skew reciprocal lattice. -/
def skewTrace : List Row → List ℤ → ℝ → ℝ
  | [],_,_ => 1
  | R::rs,h,t => ∫ n : ℤ,kernel R h t n*skewTrace rs (n::h) t ∂Measure.count

private def leading : List Row → ℝ → ℝ
  | [],_ => 1
  | R::rs,t => scale R t*leading rs t

private theorem leading_pos (rs : List Row) {t : ℝ} (ht : 0<t) : 0<leading rs t := by
  induction rs with
  | nil => norm_num [leading]
  | cons R rs ih => exact mul_pos (scale_pos R ht) ih

private theorem trace_nonneg (rs : List Row) (h : List ℤ) (t : ℝ) : 0≤skewTrace rs h t := by
  induction rs generalizing h with
  | nil => exact zero_le_one
  | cons R rs ih => exact integral_nonneg fun n => mul_nonneg (exp_pos _).le (ih _)

theorem skew_trace_measurable (rs : List Row) (h : List ℤ) : Measurable (skewTrace rs h) := by
  induction rs generalizing h with
  | nil => exact measurable_const
  | cons R rs ih =>
    have hm : Measurable (fun z : ℝ × ℤ => kernel R h z.1 z.2*skewTrace rs (z.2::h) z.1) := by
      apply measurable_from_prod_countable_left
      intro n
      exact (show Measurable fun t => kernel R h t n by unfold kernel; fun_prop).mul (ih (n::h))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := Measure.count)).measurable

/-- Exponentially accurate relative Weyl term. All constants work
simultaneously for every outer integer history. -/
theorem skew_trace_weyl (rs : List Row) :
    ∃ C : ℝ, 0≤C ∧ ∃ b : ℝ, 0<b ∧ ∀ h t, t∈Ioc (0:ℝ) 1 →
      |skewTrace rs h t/leading rs t-1|≤C*exp (-b/t) := by
  induction rs with
  | nil => exact ⟨0,le_rfl,1,zero_lt_one,by simp [skewTrace,leading]⟩
  | cons R rs ih =>
    obtain ⟨A,hA,a,ha,HA⟩ := ih
    obtain ⟨B,hB,b,hb,HB⟩ := uniform_shifted_theta R.positive
    refine ⟨A*(1+B)+B,by positivity,min a b,lt_min ha hb,?_⟩
    intro h t ht
    let e := exp (-min a b/t)
    let K := fun n : ℤ => kernel R h t n/scale R t
    let f := fun n : ℤ => skewTrace rs (n::h) t/leading rs t
    have hf (n) : |f n-1|≤A*e := (HA _ _ ht).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_left ..)) ht.1.le)) hA)
    have hi : Integrable K Measure.count := (mass h ht.1).1.div_const _
    have hn (n) : 0≤K n := div_nonneg (exp_pos _).le (scale_pos _ ht.1).le
    have hw : |(∫ n,K n ∂Measure.count)-1|≤B*exp (-b/t) := by
      dsimp [K]; rw [integral_div,(mass h ht.1).2]; exact HB _ _ ht
    have hw' := hw.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right a b)) ht.1.le)) hB)
    have hm : (∫ n,K n ∂Measure.count)≤1+B := by
      have hl : exp (-b/t)≤1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht.1.le)
      linarith only [le_abs_self ((∫ n,K n ∂Measure.count)-1),hw,mul_le_of_le_one_right hB hl]
    have hdiff (n) : ‖K n*(f n-1)‖≤K n*(A*e) := by
      rw [norm_mul,Real.norm_of_nonneg (hn _)];exact mul_le_mul_of_nonneg_left (hf _) (hn _)
    have hd := (hi.mul_const (A*e)).mono' (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall hdiff)
    have eq : skewTrace (R::rs) h t/leading (R::rs) t =
        (∫ n,K n*(f n-1) ∂Measure.count)+(∫ n,K n ∂Measure.count) := by
      rw [←integral_add hd hi,skewTrace,leading,←integral_div]
      apply integral_congr_ae; apply Filter.Eventually.of_forall; intro n
      dsimp [K,f]; ring
    rw [eq,add_sub_assoc]
    apply (abs_add_le ..).trans
    have hnorm := norm_integral_le_integral_norm (μ := Measure.count) (fun n => K n*(f n-1))
    rw [Real.norm_eq_abs] at hnorm
    apply (add_le_add hnorm hw').trans
    have hg := (integral_mono hd.norm (hi.mul_const (A*e)) hdiff).trans_eq (integral_mul_const _ _)
    have hh := hg.trans (mul_le_mul_of_nonneg_right hm (by dsimp [e]; positivity : 0≤A*e))
    linarith only [hh]

/-- Uniformly bounded late heat trace, including a possible zero mode. -/
theorem skew_trace_late (rs : List Row) : ∃ L : ℝ, 0≤L ∧ ∀ h t, 1≤t → skewTrace rs h t≤L := by
  induction rs with
  | nil => exact ⟨1,zero_le_one,fun _ _ _ => le_rfl⟩
  | cons R rs ih =>
    obtain ⟨B,hB,H⟩ := ih
    have hD := sq_pos_of_pos R.positive
    refine ⟨normalTheta (R.spacing^2) 0*B,mul_nonneg (tsum_nonneg (fun _ => (exp_pos _).le)) hB,?_⟩
    intro h t ht
    have ht' := zero_lt_one.trans_le ht
    have hs := (mass (R := R) h ht').1
    have hb (n) : ‖kernel R h t n*skewTrace rs (n::h) t‖≤kernel R h t n*B := by
      rw [Real.norm_of_nonneg (mul_nonneg (show 0≤kernel R h t n from (exp_pos _).le) (trace_nonneg ..))]
      exact mul_le_mul_of_nonneg_left (H _ _ ht) (exp_pos _).le
    have hi := (hs.mul_const B).mono' (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall hb)
    have bound : normalTheta (t*R.spacing^2) (R.shift h) ≤ normalTheta (R.spacing^2) 0 := by
      have hx : normalTheta (t*R.spacing^2) (R.shift h) ≤ normalTheta (R.spacing^2) (R.shift h) := by
        apply (shifted_summable (mul_pos ht' hD) _).tsum_le_tsum _ (shifted_summable hD _)
        intro n
        apply exp_le_exp.mpr (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
        exact neg_le_neg (le_mul_of_one_le_left hD.le ht)
      apply hx.trans
      by_cases hz : ∃ z : ℤ,R.shift h=(z:ℝ)
      · obtain ⟨z,hz⟩ := hz; rw [hz,normalTheta_integer_shift]
      · exact (sub_pos.mp (relativeNormalTheta_positive hD (not_exists.mp hz))).le
    unfold skewTrace
    apply (integral_mono hi (hs.mul_const B) (fun n => (le_abs_self _).trans (hb n))).trans
    rw [integral_mul_const,(mass h ht').2]
    exact mul_le_mul_of_nonneg_right bound hB

private theorem history_bound (rs : List Row) {t : ℝ} (ht : 0<t) :
    ∃ L : ℝ, ∀ h,skewTrace rs h t≤L := by
  by_cases ht1 : t≤1
  · obtain ⟨C,hC,b,hb,H⟩ := skew_trace_weyl rs
    refine ⟨(1+C*exp (-b/t))*leading rs t,fun h => ?_⟩
    apply (div_le_iff₀ (leading_pos rs ht)).mp
    linarith only [le_abs_self (skewTrace rs h t/leading rs t-1),H h t ⟨ht,ht1⟩]
  · obtain ⟨L,_,H⟩ := skew_trace_late rs;exact ⟨L,fun h => H h t (le_of_not_ge ht1)⟩

/-- The energy before any partial trace: each row is evaluated on the
original integer word, with all previous labels available. -/
def skewEnergy : (rs : List Row) → List ℤ → (Fin rs.length → ℤ) → ℝ
  | [],_,_ => 0
  | R::rs,h,k => (R.spacing*((k (0 : Fin (rs.length+1)):ℝ)-R.shift h))^2 + skewEnergy rs (k (0 : Fin (rs.length+1))::h) (fun i => k i.succ)

set_option maxHeartbeats 600000 in
theorem skew_trace_modes (rs : List Row) (h : List ℤ) {t : ℝ} (ht : 0<t) :
    let f := fun k : Fin rs.length → ℤ => exp (-t*skewEnergy rs h k)
    Summable f ∧ (∑' k,f k)=skewTrace rs h t := by
  induction rs generalizing h with
  | nil =>
    letI : Fintype (Fin 0 → ℤ) := Fintype.ofSubsingleton default
    constructor
    · change Summable (fun _ : Fin 0 → ℤ => exp (-t*0))
      exact (hasSum_fintype _).summable
    · simp [skewEnergy,skewTrace]
  | cons R rs ih =>
    let f := fun k : Fin (R::rs).length → ℤ => exp (-t*skewEnergy (R::rs) h k)
    let e := Fin.consEquiv (fun _ : Fin (rs.length+1) => ℤ)
    let G := fun s : ℤ × (Fin rs.length → ℤ) => kernel R h t s.1*exp (-t*skewEnergy rs (s.1::h) s.2)
    have eq (s) : f (e s)=G s := by
      rcases s with ⟨n,k⟩
      simp only [f,G,e,Fin.consEquiv,Equiv.coe_fn_mk,skewEnergy,Fin.cons_zero,Fin.cons_succ]
      unfold kernel; rw [←exp_add];congr 1;ring
    have hinner (n : ℤ) : Summable (fun k => G (n,k)) := (ih (n::h)).1.mul_left (kernel R h t n)
    have sum n : (∑' k,G (n,k))=kernel R h t n*skewTrace rs (n::h) t := by
      dsimp [G];rw [tsum_mul_left,(ih _).2]
    obtain ⟨L,H⟩ := history_bound rs ht
    have hk : Summable (kernel R h t) := shifted_summable (mul_pos ht (sq_pos_of_pos R.positive)) _
    have houter : Summable (fun n => kernel R h t n*skewTrace rs (n::h) t) :=
      (hk.mul_right L).of_nonneg_of_le (fun n => mul_nonneg (exp_pos _).le (trace_nonneg ..))
        (fun n => mul_le_mul_of_nonneg_left (H _) (exp_pos _).le)
    have hG : Summable G := (summable_prod_of_nonneg (fun s => mul_nonneg (exp_pos _).le (exp_pos _).le)).mpr
      ⟨hinner,houter.congr (fun n => (sum n).symm)⟩
    have hf : Summable f := e.summable_iff.mp (by simpa only [Function.comp_def,eq] using hG)
    refine ⟨hf,?_⟩
    change (∑' k,f k)=_
    refine (e.tsum_eq f).symm.trans ((tsum_congr eq).trans (hG.tsum_prod.trans ((tsum_congr sum).trans ?_)))
    change _=(∫ n : ℤ,kernel R h t n*skewTrace rs (n::h) t ∂Measure.count)
    have hi : Integrable (fun n => kernel R h t n*skewTrace rs (n::h) t) Measure.count :=
      integrable_count_iff.mpr (by
        convert houter using 1;funext n;exact Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (trace_nonneg ..)))
    rw [integral_countable' hi];simp [Measure.real]

/-- Four triangular reciprocal spacings with arbitrary off-diagonal
shifts: the same carrier volume fixes the free-log coefficient. -/
theorem skew_remainder (r₀ r₁ r₂ r₃ : Row) (h : List ℤ) :
    let rs := [r₀,r₁,r₂,r₃]
    let D : Fin 4 → ℝ := ![r₀.spacing,r₁.spacing,r₂.spacing,r₃.spacing]
    IntegrableOn (remainder (3*carrierVolume D/(16*π^2)) (fun t => 3*skewTrace rs h t)) (Ioi 0) := by
  intro rs D
  let V := carrierVolume D
  have hD (i : Fin 4) : 0<D i := by fin_cases i <;> first | exact r₀.positive | exact r₁.positive | exact r₂.positive | exact r₃.positive
  have hV : 0<V := Finset.prod_pos fun i _ => div_pos (by positivity) (hD i)
  have hlead (t : ℝ) (ht : 0<t) : leading rs t=V/(16*π^2)/t^2 := by
    dsimp [leading,scale,rs,V,carrierVolume,D]
    simp only [Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one]
    have hs : sqrt (π/t)^4=(π/t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (div_nonneg pi_pos.le ht.le)]
    have hp := pi_pos.ne'
    field_simp [r₀.positive.ne',r₁.positive.ne',r₂.positive.ne',r₃.positive.ne',ht.ne',hp] at hs ⊢
    nlinarith only [hs]
  obtain ⟨C,hC,b,hb,H⟩ := skew_trace_weyl rs
  obtain ⟨L,hL,hl⟩ := skew_trace_late rs
  apply remainder_integrable (measurable_const.mul (skew_trace_measurable rs _)) (L := 3*L) (C := 3*V/(16*π^2)*C) hb
  · intro t ht
    have hpos := leading_pos rs ht.1
    have H' := mul_le_mul_of_nonneg_right (H h t ht) hpos.le
    have he (x : ℝ) : |x| * leading rs t=|x*leading rs t| := by rw [abs_mul,abs_of_pos hpos]
    rw [he,sub_mul,div_mul_cancel₀ _ hpos.ne',one_mul] at H'
    have hh := mul_le_mul_of_nonneg_left H' (show 0≤(3:ℝ) by norm_num)
    rw [hlead t ht.1] at hh
    convert hh using 1
    · rw [←abs_of_nonneg (by norm_num : 0≤(3:ℝ)),←abs_mul];congr 1;dsimp [V];ring
    · ring
  · intro t ht
    rw [abs_of_nonneg (mul_nonneg (by norm_num : 0≤(3:ℝ)) (trace_nonneg rs _ _))]
    exact mul_le_mul_of_nonneg_left (hl _ t (le_of_lt ht)) (by norm_num)


end UV.MarkedRoot

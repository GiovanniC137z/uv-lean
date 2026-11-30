import UV.MarkedRootEndpoint
import UV.ContinueOrderedTorusGaussian

/-! The full shifted rectangular reciprocal lattice on one Euclidean carrier.
The four spacings refer to an orthonormal chart; the normal midpoint r is
a separate variable. -/
noncomputable section
open MeasureTheory Real Set UV.ContinueNormalHolonomy
namespace UV.MarkedRoot

private def winding (D a t : ℝ) := ∑' n : ℤ,
  exp (-π^2/(t*D^2)*(n:ℝ)^2)*cos (2*π*(n:ℝ)*a)

private def WeylFactor (f : ℝ → ℝ) := ∃ C : ℝ, 0≤C ∧ ∃ b : ℝ, 0<b ∧
  ∀ t∈Ioc (0:ℝ) 1, |f t-1| ≤ C*exp (-b/t)

set_option maxHeartbeats 600000 in
private theorem uniform_winding {D : ℝ} (hD : 0<D) :
    ∃ C : ℝ, 0≤C ∧ ∃ b : ℝ, 0<b ∧ ∀ a t : ℝ, t∈Ioc 0 1 → |winding D a t-1|≤C*exp (-b/t) := by
  let b := π^2/(2*D^2)
  have hb : 0<b := by dsimp [b]; positivity
  let G := fun n : ℤ => exp (-(b*(n:ℝ)^2))
  have hs : Summable G := ExtendNativeHolonomy.normalWinding_gaussian_summable hb
  refine ⟨∑' n, G n,tsum_nonneg (fun _ => (exp_pos _).le),b,hb,?_⟩
  intro a t ht
  let f := fun n : ℤ => exp (-π^2/(t*D^2)*(n:ℝ)^2)*cos (2*π*(n:ℝ)*a)
  let o := fun n : ℤ => if n=(0:ℤ) then (1:ℝ) else 0
  have so : HasSum o 1 := hasSum_ite_eq 0 1
  have bound (n : ℤ) : ‖f n-o n‖ ≤ exp (-b/t)*G n := by
    by_cases h : n=0
    · simp [f,o,h,G, le_of_lt (exp_pos _)]
    · have hn : (1:ℝ)≤(n:ℝ)^2 := by
        exact_mod_cast (show (1:ℤ)≤n^2 by have : 0<n^2 := sq_pos_of_ne_zero h; omega)
      simp only [o,if_neg h,sub_zero,f,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      apply (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
      dsimp only [G]
      rw [show -π^2/(t*D^2)= -(2*b)/t by dsimp [b]; field_simp,←exp_add,exp_le_exp]
      apply (mul_le_mul_iff_of_pos_right ht.1).mp
      rw [add_mul,mul_right_comm (_/t) _ t,div_mul_cancel₀ _ ht.1.ne',div_mul_cancel₀ _ ht.1.ne']
      nlinarith [mul_le_mul_of_nonneg_left hn hb.le,
        mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg hb.le (sq_nonneg (n:ℝ)))]
  have sg := hs.mul_left (exp (-b/t))
  have sd : Summable (fun n => f n-o n) := sg.of_norm_bounded bound
  have sf : Summable f := by simpa only [Pi.add_apply,sub_add_cancel] using sd.add so.summable
  rw [winding,←show (∑' n, o n)=1 from so.tsum_eq,←sf.tsum_sub so.summable]
  apply (norm_tsum_le_tsum_norm sd.norm).trans
  apply (sd.norm.tsum_le_tsum bound sg).trans_eq
  rw [tsum_mul_left,mul_comm]

private theorem winding_estimate {D : ℝ} (hD : 0<D) (a : ℝ) : WeylFactor (winding D a) := by
  obtain ⟨C,hC,b,hb,H⟩ := uniform_winding hD
  exact ⟨C,hC,b,hb,H a⟩

/-- The same one-dimensional error constants work for every shift. This
uniformity allows a holonomy in one coordinate to depend on the other
integer mode labels in a skew lattice basis. -/
theorem uniform_shifted_theta {D : ℝ} (hD : 0<D) :
    ∃ C : ℝ, 0≤C ∧ ∃ b : ℝ, 0<b ∧ ∀ a t : ℝ, t∈Ioc 0 1 →
      |normalTheta (t*D^2) a/(sqrt (π/t)/D)-1|≤C*exp (-b/t) := by
  obtain ⟨C,hC,b,hb,H⟩ := uniform_winding hD
  refine ⟨C,hC,b,hb,?_⟩
  intro a t ht
  have hpos : 0<sqrt (π/t)/D := div_pos (sqrt_pos.mpr (div_pos pi_pos ht.1)) hD
  rw [normalTheta_poisson (mul_pos ht.1 (sq_pos_of_pos hD)),←div_div,sqrt_div (div_nonneg pi_pos.le ht.1.le),sqrt_sq hD.le,mul_div_cancel_left₀ _ hpos.ne']
  exact H a t ht

private theorem factor_mul {f g : ℝ → ℝ} (hf : WeylFactor f) (hg : WeylFactor g) :
    WeylFactor (fun t => f t*g t) := by
  obtain ⟨A,hA,a,ha,F⟩ := hf
  obtain ⟨B,hB,b,hb,G⟩ := hg
  refine ⟨A*(1+B)+B,by positivity,min a b,lt_min ha hb,?_⟩
  intro t ht
  let e := exp (-(min a b)/t)
  have ea : exp (-a/t)≤e := exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_left ..)) ht.1.le)
  have eb : exp (-b/t)≤e := exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right ..)) ht.1.le)
  have eb' : exp (-b/t)≤1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht.1.le)
  have bg : |g t| ≤ 1+B := by
    calc |g t| = |(g t-1)+1| := by rw [sub_add_cancel]
         _ ≤ |g t-1|+|(1:ℝ)| := abs_add_le ..
         _ ≤ 1+B := by rw [abs_one]; linarith [G t ht,mul_le_of_le_one_right hB eb']
  calc |f t*g t-1| = |(f t-1)*g t+(g t-1)| := by ring_nf
       _ ≤ |f t-1| * |g t|+|g t-1| := by simpa only [abs_mul] using abs_add_le ((f t-1)*g t) (g t-1)
       _ ≤ (A*e)*(1+B)+B*e := add_le_add
          (mul_le_mul ((F t ht).trans (mul_le_mul_of_nonneg_left ea hA)) bg (abs_nonneg _) (by dsimp [e]; positivity))
          ((G t ht).trans (mul_le_mul_of_nonneg_left eb hB))
       _ = _ := by dsimp [e]; ring

private theorem factor_product {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, WeylFactor (f i)) :
    WeylFactor (fun t => ∏ i∈s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,1,zero_lt_one,by simp⟩
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using factor_mul (hf i) ih

theorem shifted_summable {v : ℝ} (hv : 0<v) (a : ℝ) :
    Summable (fun k : ℤ => exp (-v*((k:ℝ)-a)^2)) := by
  apply ((ExtendNativeHolonomy.normalWinding_gaussian_summable (half_pos hv)).mul_left (exp (v*a^2))).of_nonneg_of_le
    (fun _ => (exp_pos _).le)
  intro k
  rw [←exp_add,exp_le_exp]
  nlinarith [mul_nonneg hv.le (sq_nonneg ((k:ℝ)-2*a))]

/-- Shift coordinates are in units of each reciprocal spacing. -/
def latticeTrace (D a : Fin 4 → ℝ) (t : ℝ) := 3 * ∏ i, normalTheta (t*(D i)^2) (a i)

def carrierVolume (D : Fin 4 → ℝ) := ∏ i, (2*π/D i)

theorem lattice_trace_modes {D : Fin 4 → ℝ} (hD : ∀ i, 0<D i) (a : Fin 4 → ℝ) {t : ℝ} (ht : 0<t) :
    latticeTrace D a t = 3*∑' k : Fin 4 → ℤ, exp (-t*∑ i, (D i*((k i:ℝ)-a i))^2) := by
  let f (i : Fin 4) (n : ℤ) := exp (-(t*D i^2)*((n:ℝ)-a i)^2)
  have hs (i) : Summable (f i) := shifted_summable (mul_pos ht (sq_pos_of_pos (hD i))) _
  have hi (i) : Integrable (f i) Measure.count := integrable_count_iff.mpr
    (by simpa only [f,Real.norm_of_nonneg (exp_pos _).le] using hs i)
  have hpi : Measure.pi (fun _ : Fin 4 => (Measure.count : Measure ℤ)) = Measure.count := by
    apply Measure.ext_of_singleton; intro k
    rw [← Set.univ_pi_singleton k,Measure.pi_pi,Set.univ_pi_singleton]; simp
  have hi' := Integrable.fintype_prod hi
  rw [hpi] at hi'
  have hprod (k : Fin 4 → ℤ) : exp (-t*∑ i, (D i*((k i:ℝ)-a i))^2) = ∏ i, f i (k i) := by
    rw [Finset.mul_sum,exp_sum]
    apply Finset.prod_congr rfl
    intro i _; unfold f; congr 1; ring
  unfold latticeTrace
  congr 1
  simp_rw [hprod]
  calc ∏ i, normalTheta (t*(D i)^2) (a i) = ∏ i, ∫ n, f i n ∂Measure.count := by
         apply Finset.prod_congr rfl; intro i _; rw [integral_countable' (hi i)]
         simp [Measure.real,normalTheta,f]
       _ = ∫ k : Fin 4 → ℤ, ∏ i, f i (k i) ∂Measure.count := by rw [←hpi,integral_fintype_prod_eq_prod]
       _ = _ := by simpa [Measure.real] using integral_countable' hi'

theorem lattice_trace_measurable (D a : Fin 4 → ℝ) : Measurable (latticeTrace D a) := by
  apply measurable_const.mul (Finset.measurable_prod _ ?_)
  intro i _
  let f := fun z : ℝ × ℤ => exp (-(z.1*(D i)^2)*((z.2:ℝ)-a i)^2)
  have hm : Measurable f := by unfold f; fun_prop
  have hint := (hm.stronglyMeasurable.integral_prod_right' (ν := Measure.count)).measurable
  convert hint using 1
  funext t
  by_cases hi : Integrable (fun k => f (t,k)) Measure.count
  · rw [integral_countable' hi]; simp [normalTheta,f,Measure.real]
  · have hn : ¬Summable (fun k => f (t,k)) := by
      intro hs; apply hi; apply integrable_count_iff.mpr
      simpa only [f,Real.norm_of_nonneg (exp_pos _).le] using hs
    rw [integral_undef hi]
    exact tsum_eq_zero_of_not_summable hn

private theorem volume_pos {D : Fin 4 → ℝ} (hD : ∀ i,0<D i) : 0<carrierVolume D :=
  Finset.prod_pos (fun i _ => div_pos (by positivity) (hD i))

private theorem poisson_product {D : Fin 4 → ℝ} (hD : ∀ i,0<D i) (a : Fin 4 → ℝ)
    {t : ℝ} (ht : 0<t) : latticeTrace D a t =
    (3*carrierVolume D/(16*π^2)/t^2) * ∏ i, winding (D i) (a i) t := by
  let P := ∏ i, D i
  have hP : 0<P := Finset.prod_pos (fun i _ => hD i)
  have hp : 0 < π := pi_pos
  have R (i : Fin 4) : normalTheta (t*D i^2) (a i)=
      (sqrt (π/t)/D i)*winding (D i) (a i) t := by
    rw [normalTheta_poisson (mul_pos ht (sq_pos_of_pos (hD i)))]
    unfold winding
    rw [←div_div,sqrt_div (div_nonneg hp.le ht.le),sqrt_sq (hD i).le]
  have hs : sqrt (π/t)^4=(π/t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (div_nonneg hp.le ht.le)]
  simp only [latticeTrace,R,Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hs,carrierVolume]
  change 3*((π/t)^2/P*_) = 3*((2^4*π^4)/P)/(16*π^2)/t^2*_
  field_simp [hP.ne',ht.ne',hp.ne']
  ring

/-- The lattice spectral sum supplies its Weyl remainder at short times
and a bounded heat trace at late times. Both estimates retain the full
shifted lattice, including shifts with a zero-energy mode. -/
theorem lattice_weyl_remainder {D : Fin 4 → ℝ} (hD : ∀ i,0<D i) (a : Fin 4 → ℝ) :
    IntegrableOn (remainder (3*carrierVolume D/(16*π^2)) (latticeTrace D a)) (Ioi 0) := by
  obtain ⟨C,hC,b,hb,F⟩ := factor_product Finset.univ (fun i => winding (D i) (a i)) (fun i => winding_estimate (hD i) _)
  let h := 3*carrierVolume D/(16*π^2)
  have hh : 0<h := div_pos (mul_pos (by norm_num) (volume_pos hD)) (by positivity)
  apply remainder_integrable (lattice_trace_measurable D a) (C := h*C) (L := latticeTrace D a 1) hb
  · intro t ht
    rw [poisson_product hD a ht.1]
    change |h/t^2*_ - h/t^2| ≤ _
    rw [←mul_sub_one,abs_mul,abs_of_pos (div_pos hh (sq_pos_of_pos ht.1))]
    apply (mul_le_mul_of_nonneg_left (F t ht) (div_nonneg hh.le (sq_nonneg _))).trans_eq
    ring
  · intro t ht
    have hl : 1≤t := le_of_lt ht
    have hn (v a : ℝ) : 0≤normalTheta v a := tsum_nonneg fun _ => (exp_pos _).le
    unfold latticeTrace
    rw [abs_of_nonneg (mul_nonneg (by norm_num : 0≤(3:ℝ)) (Finset.prod_nonneg (fun i _ => hn _ _)))]
    apply mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => hn _ _) ?_) (by norm_num)
    intro i _
    have v := sq_pos_of_pos (hD i)
    apply (shifted_summable (mul_pos (zero_lt_one.trans_le hl) v) _).tsum_le_tsum _ (shifted_summable (mul_pos zero_lt_one v) _)
    intro n
    apply exp_le_exp.mpr (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
    exact neg_le_neg (mul_le_mul_of_nonneg_right hl v.le)

theorem lattice_free_log {D : Fin 4 → ℝ} (hD : ∀ i,0<D i) (a : Fin 4 → ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, 0<r →
      |freeLog (latticeTrace D a) r-(3*carrierVolume D/(16*π^3))/r^6|≤C :=
  free_log_estimate (lattice_weyl_remainder hD a)

theorem lattice_marked_threshold {D : Fin 4 → ℝ} (hD : ∀ i,0<D i) (a : Fin 4 → ℝ)
    {d q E : ℝ} (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hz : u 0=0)
    (hp : ∀ r∈Ioo 0 1, 0<u r) (h₁ : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r)
    (h₂ : ∀ r∈Ioo 0 1, HasDerivAt g ((UV.HeatLinkGround.potential d q r-E)*u r) r) (N : ℝ) :
    let p := d-1
    let A := 2*q/p
    let B := 3*carrierVolume D/(16*π^3)
    IntegrableOn (weighted (freeLog (latticeTrace D a)) u N) (Ioc 0 1) ↔
      6<p ∨ (p=6 ∧ (B<A ∨ (A=B ∧ N<d+1))) :=
  marked_vacuum_threshold (volume_pos hD) (lattice_trace_measurable D a) (lattice_weyl_remainder hD a)
    hd hq u g hu hz hp h₁ h₂ N


end UV.MarkedRoot

import UV.MarkedRootLattice
import UV.ContinueMomentumRoutingExternal
import UV.Convergence
import UV.ContinueRelativeSoftShape

/-! A charged curvature word at one shared positive normal displacement.
The bound integrates the whole circulating reciprocal lattice and total
proper time. It is uniform on the closed time simplex. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.MarkedRoot

/-- Squared momenta on the successive segments of a charged loop. -/
def wordEnergy {ι : Type*} [Fintype ι] (weight : ι → ℝ) (c : ι → OSFourSpace) (a k : OSFourSpace) :=
  ∑ i, weight i * ‖k+a+c i‖^2

/-- Absolute heat factor including the midpoint density and the time power
from the Duhamel insertions, before the constant 1/(2π). -/
def wordHeat (n : ℕ) (r t Q : ℝ) := t^n/t^2 * exp (-r^2/t-t*Q)

theorem polynomial_exp_budget {x r : ℝ} (hx : 0≤x) (hr : 0<r) (h1 : r≤1) (n : ℕ) :
    (1+x)^n*exp (-(r*x)) ≤ exp 1 * n.factorial/r^n := by
  have h := pow_mul_exp_neg_le hr (show 0≤1+x by linarith) n
  calc
    _ = exp r*((1+x)^n*exp (-(r*(1+x)))) := by rw [mul_left_comm,←exp_add]; congr 2; ring
    _ ≤ exp 1*((n.factorial:ℝ)/r^n) := mul_le_mul (exp_le_exp.mpr h1) h (by positivity) (exp_pos _).le
    _ = _ := by ring

/-- Absolute estimate for every nonempty word. The shift bound P and gap δ
are checked on each segment. Zero time fractions and repeated shifts are allowed. -/
theorem charged_word_bound {ι : Type*} [Fintype ι] [Nonempty ι] (u n : ℕ)
    (weight : ι → ℝ) (hl : ∀ i,0≤weight i) (h1 : ∑ i,weight i=1) (c : ι → OSFourSpace)
    (a k : OSFourSpace) {P δ r t : ℝ} (hP : 0≤P) (hc : ∀ i, ‖c i‖≤P)
    (hd : 0≤δ) (hg : ∀ i,δ≤‖k+a+c i‖) (hr : 0<r) (hr1 : r≤1) (ht : 0<t) :
    (1+P+‖k‖)^u*wordHeat n r t (wordEnergy weight c a k) ≤
      (8*exp 1*((u+6).factorial:ℝ)*(1+‖a‖+2*P)^(u+6)/r^(u+10)) *
        normalPacketWeight k * (t^n*exp (-(δ^2/2)*t)) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => ‖k+a+c i‖) Finset.univ_nonempty
  let x := ‖k+a+c j‖
  let Q := wordEnergy weight c a k
  let S := 1+‖a‖+2*P
  have hx : 0≤x := norm_nonneg _
  have hS : 1≤S := by dsimp [S]; linarith [norm_nonneg a]
  have he : x^2≤Q := by
    calc x^2 = (∑ i,weight i)*x^2 := by rw [h1,one_mul]
         _ ≤ _ := by
           rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i hi
           exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (hj i hi) _) (hl i)
  have hy : δ^2≤Q := (pow_le_pow_left₀ hd (hg j) 2).trans he
  have hk : ‖k‖≤x+(‖a‖+P) := by
    have h := norm_sub_le (k+a+c j) (a+c j)
    rw [show k+a+c j-(a+c j)=k by abel] at h
    exact h.trans (add_le_add_left ((norm_add_le ..).trans (add_le_add_left (hc j) _)) _)
  have hbase : 1+P+‖k‖≤S*(1+x) := by dsimp [S] at *; nlinarith only [hk,mul_le_mul_of_nonneg_right hS hx]
  have hb : (1+P+‖k‖)^u*(1+‖k‖)^6 ≤ S^(u+6)*(1+x)^(u+6) := by
    rw [←mul_pow, pow_add]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) (pow_le_pow_left₀ (by positivity) (le_trans (by linarith only [hP]) hbase) _)
      (by positivity) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  have ham : 2*r*x ≤ r^2/t + t*x^2 := by
    apply (mul_le_mul_iff_of_pos_right ht).mp; rw [add_mul,div_mul_cancel₀ _ ht.ne']; nlinarith [sq_nonneg (r-t*x)]
  have hxexp : exp (-r^2/t-t*Q) ≤ exp (-(r*x))*exp (-(r^2/(2*t)))*exp (-(δ^2/2)*t) := by
    rw [←exp_add,←exp_add,exp_le_exp]
    rw [show r^2/(2*t)= (r^2/t)/2 by ring,neg_div]
    linarith only [ham,mul_le_mul_of_nonneg_left he ht.le,mul_le_mul_of_nonneg_left hy ht.le]
  have hinv : exp (-(r^2/(2*t)))/t^2 ≤ 8/r^4 := by
    have h := pow_mul_exp_neg_le (a := 1) zero_lt_one (x := r^2/(2*t)) (by positivity) 2
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one,mul_one,one_pow,div_one,one_mul] at h
    field_simp [ht.ne',hr.ne'] at h ⊢
    nlinarith only [h]
  have he' : (1+P+‖k‖)^u*(1+‖k‖)^6*exp (-(r*x)) ≤ S^(u+6)*(exp 1*((u+6).factorial:ℝ)/r^(u+6)) := by
    apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (polynomial_exp_budget hx hr hr1 _) (pow_nonneg (by linarith) _)
  have hcomb := mul_le_mul he' hinv (div_nonneg (exp_pos _).le (sq_nonneg _))
    (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
  unfold normalPacketWeight wordHeat
  rw [←div_eq_mul_inv]
  conv_rhs => rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos (by positivity) 6)).mpr
  calc
    _ ≤ (1+P+‖k‖)^u*(t^n/t^2*(exp (-(r*x))*exp (-(r^2/(2*t)))*exp (-(δ^2/2)*t)))*(1+‖k‖)^6 :=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_left hxexp (div_nonneg (pow_nonneg ht.le _) (sq_nonneg _))) (by positivity)) (by positivity)
    _ = ((1+P+‖k‖)^u*(1+‖k‖)^6*exp (-(r*x))*(exp (-(r^2/(2*t)))/t^2))*(t^n*exp (-(δ^2/2)*t)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcomb (mul_nonneg (pow_nonneg ht.le _) (exp_pos _).le)).trans_eq (by
       rw [show u+10=(u+6)+4 by omega,pow_add]; dsimp [S]; ring)

/-- On every full reciprocal four-lattice, an off-lattice holonomy supplies
one positive spectral gap for every charged routing, with either root sign. -/
theorem holonomy_gap (b : NormalReciprocalBasis) {a : OSFourSpace} (ha : a∉NormalReciprocalLattice b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ k : NormalReciprocalLattice b, δ≤‖(k:OSFourSpace)+a‖ ∧ δ≤‖(k:OSFourSpace)-a‖ := by
  let L := NormalReciprocalLattice b
  have hL : IsClosed (L : Set OSFourSpace) := by
    change IsClosed (L.toAddSubgroup : Set OSFourSpace); exact AddSubgroup.isClosed_of_discrete
  refine ⟨Metric.infDist a L,(hL.notMem_iff_infDist_pos ⟨0,L.zero_mem⟩).mp ha,?_⟩
  intro k
  have h (v : L) := Metric.infDist_le_dist_of_mem (x := a) v.property
  constructor
  · simpa only [dist_eq_norm,Submodule.coe_neg,sub_neg_eq_add,add_comm] using h (-k)
  · simpa only [dist_eq_norm,norm_sub_rev] using h k

/-- Joint absolute bound over all circulating modes, all proper times and
a probability law on time fractions, at fixed photon transfers. A vertex
may be complex, with arbitrary phases and total polynomial degree u. -/
theorem charged_word_integral {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (b : NormalReciprocalBasis) (μ : Measure X) [IsProbabilityMeasure μ]
    (u n : ℕ) {r δ P : ℝ} (hr : 0<r) (hr1 : r≤1) (hd : 0<δ) (hP : 0≤P)
    (weight : X → ι → ℝ) (hl : ∀ s i, 0≤weight s i) (h1 : ∀ s, ∑ i,weight s i=1)
    (a : OSFourSpace) (c : ι → OSFourSpace) (hc : ∀ i, ‖c i‖≤P)
    (hg : ∀ (k : NormalReciprocalLattice b) i, δ≤‖(k:OSFourSpace)+a+c i‖)
    (F : X × (NormalReciprocalLattice b × ℝ) → ℂ) (hm : Measurable F)
    (HB : ∀ s (k : NormalReciprocalLattice b) t, 0<t → ‖F (s,k,t)‖ ≤
      (1+P+‖(k:OSFourSpace)‖)^u*wordHeat n r t (wordEnergy (weight s) c a k)) :
    let ν := μ.prod ((Measure.count : Measure (NormalReciprocalLattice b)).prod (volume.restrict (Ioi (0:ℝ))))
    Integrable F ν ∧ (∫ z, ‖F z‖ ∂ν) ≤
      (8*exp 1*((u+6).factorial:ℝ)*(1+‖a‖+2*P)^(u+6)/r^(u+10)) *
        (∫ k : NormalReciprocalLattice b,normalPacketWeight (k:OSFourSpace) ∂Measure.count) *
        (n.factorial/(δ^2/2)^(n+1)) := by
  intro ν
  let K := 8*exp 1*((u+6).factorial:ℝ)*(1+‖a‖+2*P)^(u+6)/r^(u+10)
  let T := RelativeSoft.expMonomial (δ^2/2) n
  have ht := RelativeSoft.exp_monomial_integrable (show 0<δ^2/2 by positivity) n
  have hT (t : ℝ) : T t=t^n*exp (-(δ^2/2)*t) := by dsimp [T,RelativeSoft.expMonomial]; rw [neg_mul]
  let f := fun k : NormalReciprocalLattice b => normalPacketWeight (k:OSFourSpace)
  let g := fun z : NormalReciprocalLattice b × ℝ => K*f z.1*T z.2
  have hi := ((momentum_lattice_weight_count b).const_mul K).mul_prod ht
  have hi' := (integrable_const (μ := μ) (1:ℝ)).mul_prod hi
  have HM : Integrable (fun z : X × (NormalReciprocalLattice b × ℝ) => g z.2) ν := by
    simpa only [one_mul] using hi'
  have good : ∀ᵐ z ∂ν,0<z.2.2 := Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
  have bound : ∀ᵐ z ∂ν, ‖F z‖≤g z.2 := by
    filter_upwards [good] with z hz
    apply (HB z.1 z.2.1 z.2.2 hz).trans
    dsimp only [g]; rw [hT]
    exact charged_word_bound u n _ (hl _) (h1 _) c a _ hP hc hd.le (hg _) hr hr1 hz
  have hiF := HM.mono' hm.aestronglyMeasurable bound
  refine ⟨hiF,(integral_mono_ae hiF.norm HM bound).trans_eq ?_⟩
  dsimp only [ν]
  rw [show (fun z : X × (NormalReciprocalLattice b × ℝ) => g z.2)=(fun z => (1:ℝ)*g z.2) by simp,
    integral_prod_mul (fun _ : X => (1:ℝ)) g]
  simp only [integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul]
  unfold g
  rw [integral_prod_mul (fun k => K*f k) T,integral_const_mul,RelativeSoft.exp_monomial_integral (show 0<δ^2/2 by positivity)]


end UV.MarkedRoot

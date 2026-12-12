import UV.ChordFinishDisplays
import Mathlib.Analysis.Calculus.Taylor

/-! The charge-dependent radial split. The two inequalities for the
determinant deficit and the strict order of the omitted tip have to be
satisfied by the same splitting exponent. -/
noncomputable section
namespace UV.HeatLinkDeterminant
open Real MeasureTheory Set Filter
open scoped Topology ContDiff

def SplitWindow (α N : ℝ) : Prop :=
  ∃ l ε : ℝ, 0 < l ∧ 0 < ε ∧ 0 < 4*α-4*ε ∧ 0 < 7*α-6+4*l-4*ε ∧
    N < ((1+3*α)+1)/l

private theorem window_iff {α N : ℝ} (ha : 0<α) (hm : α≤6/7) (hn : 0≤N) :
    SplitWindow α N ↔ N*((6-7*α)/4) < ((1+3*α)+1) := by
  constructor
  · rintro ⟨l,ε,hl,hε,_,h,hN⟩
    exact (mul_le_mul_of_nonneg_left (by linarith : (6-7*α)/4 ≤ l) hn).trans_lt
      ((lt_div_iff₀ hl).mp hN)
  · intro h
    let b := (6-7*α)/4
    have hb : 0≤b := by dsimp [b]; linarith
    obtain ⟨l,hl,hN⟩ : ∃ l, b<l ∧ N*l<((1+3*α)+1) := by
      rcases hn.eq_or_lt with h0|hp
      · exact ⟨b+1,by linarith,by rw [←h0, zero_mul]; linarith⟩
      · obtain ⟨l,h₁,h₂⟩ := exists_between ((lt_div_iff₀' hp).mpr h)
        exact ⟨l,h₁,(lt_div_iff₀' hp).mp h₂⟩
    have hp := hb.trans_lt hl
    obtain ⟨ε,hε,he⟩ := exists_between (lt_min ha (sub_pos.mpr hl))
    have h₁ := (lt_min_iff.mp he).1
    have h₂ := (lt_min_iff.mp he).2
    dsimp [b] at h₂
    exact ⟨l,ε,hp,hε,by linarith,by linarith,(lt_div_iff₀ hp).mpr hN⟩

theorem matched_charge_threshold {α : ℝ} (ha : 0<α) (hm : α<6/7) (N : ℕ) :
    SplitWindow α N ↔ (N:ℝ)<4*((1+3*α)+1)/(6-7*α) := by
  rw [window_iff ha hm.le (by positivity),lt_div_iff₀ (by linarith : 0<6-7*α)]
  constructor <;> intro h <;> linarith

theorem matched_charge_endpoint (N : ℕ) : SplitWindow (6/7) (N+1) := by
  rw [window_iff (by norm_num) le_rfl (by positivity)]
  norm_num

theorem matched_charge_second_split (α : ℝ) :
    (∃ l : ℝ, max 0 ((6-7*α)/4) < l ∧ l < α) ↔ 6/11<α := by
  constructor
  · rintro ⟨l,h,u⟩
    linarith [(max_lt_iff.mp h).2]
  · intro h
    exact exists_between (max_lt (by linarith) (by linarith))

def chargeTerm (f : ℝ → ℂ) (e : ℝ) (k : ℕ) : ℂ :=
  ((k.factorial:ℝ)⁻¹ * e^k) • iteratedDeriv k f 0

private theorem segment {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {e B : ℝ} (N : ℕ) (hB : ∀ x, |x| ≤ |e| → ‖iteratedDeriv (N+1) f x‖ ≤ B) :
    ‖f e - ∑ k ∈ Finset.range (N+1),chargeTerm f e k‖ ≤ |e|^(N+1)*B := by
  let g := fun x => f (e*x)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.mul contDiff_id)
  have eq (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin k g (Icc 0 1) x = e^k • iteratedDeriv k f (e*x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (contDiff_infty.mp hg k).contDiffAt hx]
    exact congrFun (iteratedDeriv_comp_const_smul (contDiff_infty.mp hf k) e) x
  have h (x) (hx : x∈Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (N+1) g (Icc 0 1) x‖ ≤ |e|^(N+1)*B := by
    rw [eq _ x hx,norm_smul,norm_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _ (by rw [abs_mul,abs_of_nonneg hx.1]
                                              exact mul_le_of_le_one_right (abs_nonneg _) hx.2)) (by positivity)
  have hc : ContDiff ℝ (N+1) g := by simpa using contDiff_infty.mp hg (N+1)
  have H := taylor_mean_remainder_bound zero_le_one hc.contDiffOn (right_mem_Icc.mpr zero_le_one) h
  have E : taylorWithinEval g N (Icc 0 1) 0 1 = ∑ k ∈ Finset.range (N+1),chargeTerm f e k := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl; intro k _
    rw [eq k 0 (left_mem_Icc.mpr zero_le_one),chargeTerm,mul_zero,sub_zero,one_pow,mul_one,smul_smul]
  rw [E,show g 1=f e by simp [g],sub_zero,one_pow,mul_one] at H
  exact H.trans (div_le_self ((norm_nonneg _).trans (h _ (left_mem_Icc.mpr zero_le_one)))
    (by exact_mod_cast Nat.factorial_pos N))


private theorem cutoff {l e r : ℝ} (hl : 0<l)
    (h : |e|^(1/l) ≤ r) : |e| ≤ r^l := by
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg e) _) h hl.le
  rwa [←Real.rpow_mul (abs_nonneg _),one_div,inv_mul_cancel₀ hl.ne',Real.rpow_one] at h'

set_option maxHeartbeats 240000 in
/-- The r-dependent charge interval supplies all the Taylor bounds used here.
Outside it only the unmarked density is estimated. The scalar derivatives
are along the real charge line and the densities can be complex. -/
theorem integrated_charge_split (F : ℝ → ℝ → ℂ) (N : ℕ)
    {l d B e : ℝ} (hl : 0<l) (hd : 0≤d) (hB : 0≤B) (he : |e|≤1)
    (smooth : ∀ r ∈ Ioc (0:ℝ) 1, ContDiff ℝ ∞ (F r))
    (size : ∀ r ∈ Ioc (0:ℝ) 1, ‖F r e‖ ≤ B*r^d)
    (jet : ∀ r ∈ Ioc (0:ℝ) 1, ∀ k ≤ N+1, ∀ x : ℝ, |x| ≤ r^l →
      ‖iteratedDeriv k (F r) x‖ ≤ B*r^d)
    (meas : AEStronglyMeasurable (fun r => F r e) (volume.restrict (Ioc (0:ℝ) 1)))
    (jets : ∀ k ≤ N, AEStronglyMeasurable (fun r => iteratedDeriv k (F r) 0)
      (volume.restrict (Ioc (0:ℝ) 1))) :
    let c := fun k : ℕ => (k.factorial:ℝ)⁻¹ • (∫ r in Ioc (0:ℝ) 1, iteratedDeriv k (F r) 0)
    IntegrableOn (fun r => F r e) (Ioc (0:ℝ) 1) ∧
    (∀ k ≤ N, IntegrableOn (fun r => iteratedDeriv k (F r) 0) (Ioc (0:ℝ) 1)) ∧
    ‖(∫ r in Ioc (0:ℝ) 1, F r e) - ∑ k ∈ Finset.range (N+1), e^k • c k‖ ≤
      B*|e|^(N+1) + (N+2:ℝ)*B*|e|^((d+1)/l) := by
  intro c
  let S := Ioc (0:ℝ) 1
  let t := |e|^(1/l)
  have ht : 0≤t := by unfold t; positivity
  have ht1 : t≤1 := Real.rpow_le_one (abs_nonneg _) he (by positivity)
  have upper (r) (hr : r ∈ S) : B*r^d ≤ B :=
    mul_le_of_le_one_right hB (Real.rpow_le_one hr.1.le hr.2 hd)
  have jt (r) (hr : r ∈ S) (k : ℕ) (hk : k ≤ N) :
      ‖iteratedDeriv k (F r) 0‖ ≤ B*r^d :=
    jet r hr k (Nat.le_succ_of_le hk) 0 (by rw [abs_zero]; exact Real.rpow_nonneg hr.1.le _)
  have ic (b : ℝ) : IntegrableOn (fun _ => b) S := integrableOn_const measure_Ioc_lt_top.ne
  have iF : IntegrableOn (fun r => F r e) S := (ic B).mono' meas
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => (size r hr).trans (upper r hr))
  have ij (k : ℕ) (hk : k≤N) : IntegrableOn (fun r => iteratedDeriv k (F r) 0) S :=
    (ic B).mono' (jets k hk)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => (jt r hr k hk).trans (upper r hr))
  refine ⟨iF,ij,?_⟩
  let T := Finset.range (N+1)
  let p := fun k r => chargeTerm (F r) e k
  have ip (k) (hk : k ∈ T) : IntegrableOn (p k) S :=
    by
      unfold p chargeTerm
      exact Integrable.smul ((k.factorial:ℝ)⁻¹ * e^k) (ij k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have ep : ∑ k ∈ T, e^k • c k = ∫ r in S, ∑ k ∈ T, p k r := by
    rw [integral_finset_sum (f := p) T ip]
    apply Finset.sum_congr rfl; intro k _
    unfold c p chargeTerm
    rw [integral_smul,smul_smul,mul_comm]
  let D := (N+2:ℝ)*B*t^d
  have hp : 0≤D := by unfold D; positivity
  have iD := Integrable.indicator (ic D) (measurableSet_Ioc (a:=0) (b:=t))
  have it := ic (B*|e|^(N+1))
  rw [ep,←integral_sub iF (integrable_finset_sum (f:=p) T ip)]
  refine (norm_integral_le_of_norm_le (it.add iD) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [Pi.add_apply]
    by_cases h : r ∈ Ioc 0 t
    · rw [indicator_of_mem h]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have hu := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1.le h.2 hd) hB
      apply (norm_sub_le ..).trans
      have terms : ‖∑ k ∈ T,p k r‖ ≤ ∑ _k ∈ T, B*t^d := by
        apply (norm_sum_le ..).trans
        apply Finset.sum_le_sum; intro k hk
        have wk : (k.factorial:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
        simp only [p,chargeTerm,norm_smul,norm_mul,Real.norm_eq_abs,abs_inv,abs_pow,
          abs_of_nonneg (Nat.cast_nonneg k.factorial : (0:ℝ) ≤ _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ wk (by positivity)
          (pow_le_one₀ (abs_nonneg _) he))).trans ?_
        exact (jt r hr k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans hu
      apply (add_le_add ((size r hr).trans hu) terms).trans_eq
      simp [T,D]
      ring
    · rw [indicator_of_notMem h,add_zero]
      have u := cutoff hl (le_of_not_ge (fun h' => h ⟨hr.1,h'⟩))
      exact (segment (smooth r hr) N (fun x hx => (jet r hr _ le_rfl x
        (hx.trans u)).trans (upper r hr))).trans_eq (mul_comm ..)
  · simp only [Pi.add_apply]
    rw [integral_add it iD,setIntegral_indicator measurableSet_Ioc]
    have sub : Ioc (0:ℝ) t ⊆ S := fun _ h => ⟨h.1,h.2.trans ht1⟩
    rw [inter_eq_self_of_subset_right sub,setIntegral_const,setIntegral_const,Real.volume_real_Ioc]
    have te : t^d*t = |e|^((d+1)/l) := by
      rw [show t^d*t=t^(d+1) from by rw [Real.rpow_add_of_nonneg ht hd zero_le_one,Real.rpow_one]]
      unfold t
      rw [←Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    simp only [Real.volume_real_Ioc,smul_eq_mul,sub_zero,max_eq_left ht,max_eq_left zero_le_one]
    rw [←te]
    unfold D
    exact le_of_eq (by ring)

end UV.HeatLinkDeterminant

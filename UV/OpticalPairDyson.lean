import UV.OpticalPairVolume
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc

/-! Time-ordered vacuum evolution along an arbitrary continuous radial hop on a
finite slab. Bounds are obtained from the ordered integrals of the actual matrix. -/

noncomputable section

namespace UV.OpticalPairVolume

open Set MeasureTheory Real
open scoped Topology

private abbrev Slot := ℝ × ℝ

private def generator (m b : ℝ) : Slot →L[ℝ] Slot :=
  (b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ - (2*m) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The n-fold ordered integral of the two-slot hopping generator applied to the initial vacuum. -/
def ordered (m : ℝ) (b : ℝ → ℝ) : ℕ → ℝ → Slot
  | 0, _ => (1,0)
  | n+1, t => ∫ s in (0:ℝ)..t, generator m (b s) (ordered m b n s)

/-- Vacuum and pair components of the onsite time-ordered transfer. -/
def timeOrderedSlot (m : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := ∑' n, ordered m b n t

private theorem ordered_congr {b c : ℝ → ℝ} {T : ℝ} (he : EqOn b c (Icc 0 T))
    (m : ℝ) (n : ℕ) : EqOn (ordered m b n) (ordered m c n) (Icc 0 T) := by
  induction n with
  | zero => intro t _; rfl
  | succ n ih =>
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    change generator m (b s) (ordered m b n s) = generator m (c s) (ordered m c n s)
    rw [he hs', ih hs']

private theorem generator_cont {m : ℝ} {b : ℝ → ℝ} (hb : Continuous b)
    {f : ℝ → Slot} (hf : Continuous f) : Continuous (fun s => generator m (b s) (f s)) :=
  (hb.mul hf.snd).prodMk ((hb.mul hf.fst).sub (continuous_const.mul hf.snd))

private theorem ordered_cont (m : ℝ) {b : ℝ → ℝ} (hb : Continuous b) :
    ∀ n, Continuous (ordered m b n)
  | 0 => continuous_const
  | n+1 => continuous_iff_continuousAt.mpr fun t => by
    have c := generator_cont (m := m) hb (ordered_cont m hb n)
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).continuousAt

private theorem generator_norm (m b : ℝ) (z : Slot) :
    ‖generator m b z‖ ≤ (|b|+|2*m|)*‖z‖ := by
  have a : |z.1| ≤ ‖z‖ := le_max_left _ _
  have d : |z.2| ≤ ‖z‖ := le_max_right _ _
  change max |b*z.2| |b*z.1-2*m*z.2| ≤ _
  rw [add_mul]
  refine max_le ?_ ?_
  · rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left d (abs_nonneg b), mul_nonneg (abs_nonneg (2*m)) (norm_nonneg z)]
  · apply (abs_sub _ _).trans
    rw [abs_mul b, abs_mul (2*m)]
    exact add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _)) (mul_le_mul_of_nonneg_left d (abs_nonneg _))

private theorem ordered_bound {m T C : ℝ} {b : ℝ → ℝ} (hb : Continuous b) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 0 T, |b t| + |2*m| ≤ C) (n : ℕ) :
    ∀ t ∈ Icc 0 T, ‖ordered m b n t‖ ≤ (C*t)^n/n.factorial := by
  induction n with
  | zero => intro t _; norm_num [ordered, Prod.norm_def]
  | succ n ih =>
    intro t ht
    have c := generator_cont (m := m) hb (ordered_cont m hb n)
    let K := C ^ (n+1) / n.factorial
    have bound (s : ℝ) (hs : s ∈ Icc 0 t) :
        ‖generator m (b s) (ordered m b n s)‖ ≤ K*s^n := by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      calc
        _ ≤ (|b s|+|2*m|)*‖ordered m b n s‖ := generator_norm ..
        _ ≤ C*((C*s)^n/n.factorial) := mul_le_mul (h s hs') (ih s hs') (norm_nonneg _) hC
        _ = K*s^n := by dsimp [K]; rw [mul_pow, pow_succ]; ring
    calc
      ‖ordered m b (n+1) t‖ ≤ _ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0:ℝ)..t, K*s^n := intervalIntegral.integral_mono_on ht.1
        (c.norm.intervalIntegrable _ _) ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _) bound
      _ = (C*t)^(n+1)/(n+1).factorial := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_pow]
        dsimp [K]
        field_simp

/-- The ordinary time-ordered series constructs the onsite-vacuum evolution for
every continuous path on the entire prescribed slab, with no small-hop assumption. -/
theorem continuous_pair_evolution {m T : ℝ} (hT : 0 ≤ T) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc 0 T)) :
    ∃ P : PairEvolution m T b, ∀ t ∈ Icc 0 T,
      Summable (fun n => ordered m b n t) ∧ (P.vacuum t, P.pair t) = timeOrderedSlot m b t := by
  let c := IccExtend hT (Icc 0 T |>.restrict b)
  have hc : Continuous c := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp hb)
  have eqc {t : ℝ} (ht : t ∈ Icc 0 T) : c t = b t := IccExtend_of_mem hT _ ht
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (f := fun t => |c t|+|2*m|) (hc.abs.add continuous_const).continuousOn
  have hK (t : ℝ) (ht : t ∈ Icc 0 T) : |c t|+|2*m| ≤ M := hM (mem_image_of_mem _ ht)
  have hM0 : 0 ≤ M := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hK 0 (left_mem_Icc.mpr hT))
  let U (n : ℕ) := (M*T)^n / n.factorial
  have hu : Summable U := Real.summable_pow_div_factorial _
  have bd (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖ordered m c n t‖ ≤ U n :=
    (ordered_bound hc hM0 hK n t ht).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hM0 ht.1)
        (mul_le_mul_of_nonneg_left ht.2 hM0) n) (by positivity))
  let Z (t : ℝ) := ∑' n, ordered m c n t
  have hZ : ContinuousOn Z (Icc 0 T) := continuousOn_tsum
    (fun n => (ordered_cont m hc n).continuousOn) hu bd
  have summ {t : ℝ} (ht : t ∈ Icc 0 T) : Summable (fun n => ordered m c n t) :=
    .of_norm_bounded hu fun n => bd n t ht
  have init : Z 0 = (1,0) := by
    rw [show Z 0 = _ from (summ (left_mem_Icc.mpr hT)).tsum_eq_zero_add]
    simp [ordered]
  have derivZ (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt Z (generator m (b t) (Z t)) t := by
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have d (n : ℕ) (s : ℝ) : HasDerivAt (ordered m c (n+1)) (generator m (c s) (ordered m c n s)) s := by
      have cf := generator_cont (m := m) hc (ordered_cont m hc n)
      exact intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
        cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
    have tail : Summable (fun n => ordered m c (n+1) t) := (summable_nat_add_iff (f := fun n => ordered m c n t) 1).mpr (summ ht')
    have der := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) => ordered m c (n+1))
      (g' := fun n s => generator m (c s) (ordered m c n s)) (hu.mul_left M) isOpen_Ioo isPreconnected_Ioo
      (fun n s _ => d n s) (fun n s (hs : s ∈ Ioo 0 T) => (generator_norm ..).trans
        (mul_le_mul (hK s ⟨hs.1.le, hs.2.le⟩) (bd n s ⟨hs.1.le,hs.2.le⟩) (norm_nonneg _) hM0)) ht tail ht
    rw [← (generator m (c t)).map_tsum (summ ht'), eqc ht'] at der
    have dz := (hasDerivAt_const t ((1,0) : Slot)).add der
    rw [zero_add] at dz
    apply dz.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (summ ⟨hs.1.le,hs.2.le⟩).tsum_eq_zero_add
  refine ⟨{
    vacuum := fun s => (Z s).1
    pair := fun s => (Z s).2
    vacuum_zero := congrArg Prod.fst init
    pair_zero := congrArg Prod.snd init
    continuous_vacuum := hZ.fst
    continuous_pair := hZ.snd
    deriv_vacuum := fun t ht => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (derivZ t ht)
    deriv_pair := fun t ht => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (derivZ t ht) }, ?_⟩
  intro t ht
  have e (n : ℕ) : ordered m c n t = ordered m b n t :=
    ordered_congr (fun _ hs => eqc hs) m n ht
  constructor
  · exact (summ ht).congr e
  · exact tsum_congr e

/-- Bound the positive vacuum coefficient of the actual ordered series from
both sides for a continuous hop on the slab. -/
theorem timeOrdered_vacuum_bounds {m T B : ℝ} {b : ℝ → ℝ} (hm : 0 < m) (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hb : ContinuousOn b (Icc 0 T)) (hl : ∀ t ∈ Ioo 0 T, B ≤ b t) :
    frozenVacuum m B T ≤ (timeOrderedSlot m b T).1 ∧
    log (timeOrderedSlot m b T).1 ≤ ∫ t in (0:ℝ)..T, b t := by
  obtain ⟨P,hP⟩ := continuous_pair_evolution (m := m) hT hb
  have e := congrArg Prod.fst (hP T (right_mem_Icc.mpr hT)).2
  change P.vacuum T = _ at e
  rw [← e]
  have hp := P.positive_slot hm.le (fun s hs => hB.trans (hl s hs)) (right_mem_Icc.mpr hT)
  refine ⟨P.frozen_lower hm hT hB hl, (log_le_iff_le_exp (zero_lt_one.trans_le hp.1)).mpr ?_⟩
  let c := IccExtend hT ((Icc 0 T).restrict b)
  have hc : Continuous c := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp hb)
  have eqc {t : ℝ} (ht : t ∈ Icc 0 T) : c t = b t := IccExtend_of_mem hT _ ht
  let A (s : ℝ) := ∫ u in (0:ℝ)..s, c u
  have dA (s : ℝ) : HasDerivAt A (c s) s := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he := P.pathwise_upper (A := A) hm.le hT (fun s hs => hB.trans (hl s hs))
    (continuous_iff_continuousAt.mpr fun s => (dA s).continuousAt).continuousOn
    (fun s hs => (eqc ⟨hs.1.le,hs.2.le⟩) ▸ dA s)
  have eI : A T = ∫ s in (0:ℝ)..T, b s := intervalIntegral.integral_congr
    fun s hs => eqc (uIcc_of_le hT ▸ hs)
  rw [eI, show A 0 = 0 by simp [A], sub_zero] at he
  linarith only [he, hp.2]

/-- The finite product is the independent-slot vacuum factor along the same radial
path. The functions for distinct slots may depend on that path in any correlated way. -/
theorem finite_shell_vacuum {ι : Type*} [Fintype ι] {m T : ℝ} (hm : 0 < m) (hT : 0 ≤ T)
    (b : ι → ℝ → ℝ) (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hb : ∀ i, ContinuousOn (b i) (Icc 0 T)) (hl : ∀ i t, t ∈ Ioo 0 T → B i ≤ b i t) :
    let Z := ∏ i, (timeOrderedSlot m (b i) T).1
    0 < Z ∧ (∑ i, log (frozenVacuum m (B i) T)) ≤ log Z ∧
      log Z ≤ ∑ i, ∫ t in (0:ℝ)..T, b i t := by
  have h (i : ι) := timeOrdered_vacuum_bounds hm hT (hB i) (hb i) (hl i)
  have pos (i : ι) : 0 < frozenVacuum m (B i) T := zero_lt_one.trans_le
    ((frozenEvolution hm (B i) T).positive_slot hm.le (fun _ _ => hB i) (right_mem_Icc.mpr hT)).1
  have hp (i : ι) := (pos i).trans_le (h i).1
  dsimp only
  refine ⟨Finset.prod_pos (fun i _ => hp i), ?_⟩
  rw [Real.log_prod Finset.univ _ (fun i _ => (hp i).ne')]
  exact ⟨Finset.sum_le_sum (fun i _ => Real.log_le_log (pos i) (h i).1),
    Finset.sum_le_sum (fun i _ => (h i).2)⟩

end UV.OpticalPairVolume

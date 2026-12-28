import UV.ZeroBoxDifferences
import UV.CTFinishGraph
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Pass a difference of integrated closed terms through the true frequency and spatial measures, including repeated insertions on the same carrier. Two jets suffice for the integral identity at one step. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {Q I : Type*} [MeasurableSpace Q] {τ : I → ℝ → Q → Q}
  {k : ℕ} {A B : ℝ} {f g : Q → ℂ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : RootedHopping ι} {m : ℝ} (hm : 0<m) {r : Q → ℝ}
  (hr : Measurable r) (hI : ∀ s,|r s|≤1) (ha : Translations τ)
  {F G : CTField Q ℂ}

def intervalLaw := (volume : Measure ℝ).restrict (Ioc 0 1)

instance interval_probability : IsProbabilityMeasure intervalLaw :=
  ⟨by simp [intervalLaw,Real.volume_Ioc]⟩

def full (F : CTField Q ℂ) (s : Q) := ∫ x,F s x

include hm hr hI

theorem full_meas (h : CTCombination (ctLoop H m r) F) : Measurable (full F) :=
  (ct_loop_bounds hm hr hI h).1.stronglyMeasurable.integral_prod_right'.measurable

theorem full_bound (h : CTCombination (ctLoop H m r) F) :
    ∃ B : ℝ,0≤B ∧ ∀ s,‖full F s‖≤B := by
  obtain ⟨_,B,hB⟩ := ct_loop_bounds hm hr hI h
  exact ⟨max 0 B,le_max_left _ _,fun s => (norm_integral_le_integral_norm _).trans
    ((hB s).2.trans (le_max_right _ _))⟩

include ha

theorem full_increment (hf : CTCombination (ctLoop H m r) F)
    (hg : Varies τ (ctLoop H m r) (k+1) G) (i : I)
    (h : ∀ s x (t : ℝ),HasDerivAt (fun u => F (τ i u s) x) (G (τ i t s) x) t)
    (a : ℝ) (s : Q) :
    delta τ i a (full F) s = a • ∫ t : ℝ,full G (τ i (t*a) s) ∂intervalLaw := by
  obtain ⟨_,_,hF⟩ := ct_loop_bounds hm hr hI hf
  obtain ⟨hG,C,hc⟩ := ct_loop_bounds hm hr hI hg.base
  let y := fun t : ℝ => τ i (t*a) s
  have hy : Measurable y := (ha.meas i).comp ((measurable_id.mul_const a).prodMk measurable_const)
  let w := fun z : RootMomentum × ℝ => G (y z.2) z.1
  have hw : Measurable w := hG.comp ((hy.comp measurable_snd).prodMk measurable_fst)
  have hi : Integrable w (volume.prod intervalLaw) := by
    apply (integrable_prod_iff' hw.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => (hc (y t)).1,?_⟩
    apply (integrable_const C).mono' hw.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hc (y t)).2
  unfold delta full
  rw [←integral_sub (hF _).1 (hF _).1,
    integral_integral_swap (f:=fun t x => G (y t) x) hi.swap,←integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  have hd (t : ℝ) : HasDerivAt (fun b : ℝ => F (y b) x) (a • G (y t) x) t := by
    simpa only [y,Function.comp_def,id_eq,one_mul] using
      (h s x (t*a)).scomp t ((hasDerivAt_id t).mul_const a)
  obtain ⟨_,_,hj⟩ := hg.2 i
  have h₁ : Continuous (fun u => G (τ i u s) x) := continuous_iff_continuousAt.mpr
    fun t => (hj s x t).continuousAt
  have ht : Continuous (fun t : ℝ => a • G (y t) x) :=
    continuous_const.smul (h₁.comp (continuous_id.mul continuous_const))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun _ _ => hd _) (ht.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_smul] at hh
  simpa only [y,one_mul,zero_mul,ha.zero] using hh.symm

theorem integrated_mixed [Fintype I] (h : Varies τ (ctLoop H m r) (k+1) F) :
    ∃ A : ℝ,0≤A ∧ Mixed τ k A (full F) := by
  induction k generalizing F with
  | zero =>
    obtain ⟨A,hA,hb⟩ := full_bound hm hr hI h.base
    exact ⟨A,hA,hb⟩
  | succ k ih =>
    obtain ⟨A,hA,hb⟩ := full_bound hm hr hI h.base
    choose G hg he using h.2
    choose B hB hu using fun i => ih (hg i)
    let C := A+∑ i,B i
    have hs := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hB i)
    refine ⟨C,add_nonneg hA hs,fun s => (hb s).trans (le_add_of_nonneg_right hs),?_⟩
    intro i a
    have ht : B i ≤ C := (Finset.single_le_sum (f:=B) (fun j _ => hB j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left hA)
    rw [funext (full_increment hm hr hI ha h.base (hg i) i (he i) a)]
    apply Mixed.scale
    exact average_mixed ha (fun t s => full (G i) (τ i (t*a) s))
      ((full_meas hm hr hI (hg i).base).comp
        ((ha.meas i).comp ((measurable_fst.mul_const a).prodMk measurable_snd)))
      (fun t => ((hu i).mono ht).shift ha i (t*a))

end UV.BoxLimit
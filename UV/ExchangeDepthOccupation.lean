import UV.ExchangeDepthTwin

/-! Occupied-interval integrals for a common trajectory. The angular weight uses the square of the total count. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

abbrev slab (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
def span (q : ReturnHistory T) := Ioc q.1.1.1 q.1.1.2
def countAt (q : ReturnHistory T) (v : ℝ) : ℝ := (span q).indicator (fun _ => 1) v
def pairCount (q : Twin T) (v : ℝ) := countAt (left q) v + countAt (right q) v

theorem mem_span (q : ReturnHistory T) (h : onSlab q) :
    span q ⊆ Ioc 0 T := fun _ hv => ⟨h.1.trans hv.1,hv.2.trans h.2.2.le⟩

theorem meas_span : MeasurableSet {p : ReturnHistory T × ℝ | p.2∈span p.1} :=
  (measurableSet_lt measurable_fst.fst.fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst.fst.snd)

theorem meas_count : Measurable (Function.uncurry (@countAt T)) :=
  measurable_const.indicator meas_span

theorem count_cases (q : ReturnHistory T) (v : ℝ) : countAt q v = 0 ∨ countAt q v = 1 := by
  unfold countAt
  by_cases h : v∈span q <;> simp [h]

theorem pairCount_meas : Measurable (Function.uncurry (@pairCount T)) :=
  (meas_count.comp ((left_meas.comp measurable_fst).prodMk measurable_snd)).add
    (meas_count.comp ((right_meas.comp measurable_fst).prodMk measurable_snd))

theorem span_integral (q : ReturnHistory T) (h : onSlab q) (f : ℝ→ℝ) :
    (∫ v,(span q).indicator f v ∂slab T) = ∫ v in span q,f v := by
  have ms : MeasurableSet (span q) := measurableSet_Ioc
  rw [integral_indicator ms,slab,Measure.restrict_restrict ms,inter_eq_left.mpr (mem_span _ h)]

theorem span_int (q : ReturnHistory T) (h : onSlab q) {f : ℝ→ℝ}
    (i : IntegrableOn f (span q)) : Integrable ((span q).indicator f) (slab T) := by
  have ms : MeasurableSet (span q) := measurableSet_Ioc
  rw [integrable_indicator_iff ms,IntegrableOn,slab,Measure.restrict_restrict ms,
    inter_eq_left.mpr (mem_span _ h)]
  exact i

def clock (p : RadialHistory T) (v : ℝ) := (p.val v)⁻¹^8
def ang (p : RadialHistory T) (N : ℝ→ℝ) := ∫ v,N v ^2 * clock p v ∂slab T
def bothAng (q : Twin T) := ang q.1.2 (pairCount q)

theorem meas_ang {Ω : Type*} [MeasurableSpace Ω] {r : Ω→RadialHistory T} {N : Ω→ℝ→ℝ}
    (mr : Measurable r) (mn : Measurable (Function.uncurry N)) :
    Measurable (fun q => ang (r q) (N q)) := by
  have ev : Continuous (fun p : RadialHistory T × ℝ => p.1.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have f := ev.measurable.comp ((mr.comp (measurable_fst (β:=ℝ))).prodMk measurable_snd)
  exact ((mn.pow_const (2:ℕ)).mul (f.inv.pow_const (8:ℕ))).stronglyMeasurable.integral_prod_right'.measurable

theorem ang_nn (p : RadialHistory T) (N : ℝ→ℝ) : 0≤ang p N :=
  integral_nonneg fun v => mul_nonneg (sq_nonneg _) (by unfold clock; positivity)

theorem clock_int (p : RadialHistory T) : Integrable (clock p) (slab T) :=
  (action_integrable (s:=0) le_rfl (t:=T) le_rfl p).mono_set Ioc_subset_Icc_self

theorem ang_integrable (p : RadialHistory T) {N : ℝ→ℝ} (mN : Measurable N)
    (b : ∀ v, N v=0 ∨ N v=1 ∨ N v=2) :
    Integrable (fun v => N v ^2 * clock p v) (slab T) := by
  apply ((clock_int p).const_mul 4).mono' ((mN.pow_const 2).aestronglyMeasurable.mul (clock_int p).1)
  filter_upwards with v
  have h : N v^2 ≤ 4 := by rcases b v with e|e|e <;> norm_num [e]
  have nn : 0≤clock p v := by unfold clock; positivity
  change ‖N v^2 * clock p v‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) nn)]
  exact mul_le_mul_of_nonneg_right h nn

def oneAction (q : ReturnHistory T) := switchAction q.1.1.1 q.1.1.2 q.1.2

theorem both_lower (q : Twin T) (hq : onSlab (left q) ∧ onSlab (right q)) :
    oneAction (left q)+oneAction (right q) ≤ bothAng q := by
  let p := q.1.2
  have iv := clock_int p
  let U (q' : ReturnHistory T) := (span q').indicator (clock p)
  have i (a : ReturnHistory T) : Integrable (U a) (slab T) := iv.indicator measurableSet_Ioc
  have b (v : ℝ) : pairCount q v=0 ∨ pairCount q v=1 ∨ pairCount q v=2 := by
    rcases count_cases (left q) v with e|e <;> rcases count_cases (right q) v with h|h <;>
      norm_num [pairCount,e,h]
  have j : Measurable (pairCount q) := pairCount_meas.comp (measurable_prodMk_left (x:=q))
  have e : oneAction (left q) = ∫ v,U (left q) v ∂slab T := (span_integral _ hq.1 (clock p)).symm
  have f : oneAction (right q) = ∫ v,U (right q) v ∂slab T := (span_integral _ hq.2 (clock p)).symm
  rw [e,f,←integral_add (i _) (i _)]
  apply integral_mono ((i _).add (i _)) (ang_integrable p j b)
  intro v
  have nn : 0≤clock p v := by unfold clock; positivity
  by_cases x : v∈span (left q) <;> by_cases y : v∈span (right q) <;>
    norm_num [U,pairCount,countAt,x,y] <;> linarith

end UV.BandExchange

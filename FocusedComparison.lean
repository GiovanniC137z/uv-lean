import UV.ExchangeVariance
import UV.ExchangeCoulomb
import UV.ClosedFinishCost
import UV.ExchangeDirectMass
import UV.SwitchedFinishResult

/-! Jointly measurable full transverse and Gauss actions on arbitrary four-link data. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.current_measurable from UV.ClosedFinishCost
open private UV.ClosedReturn.freq_nonneg from UV.ExchangeVariance
open UV.MovingChargedDepth

variable {Ω : Type*} [MeasurableSpace Ω]

theorem maxwell_nn {V : ℝ} (hV : 0<V) (d : ℝ) (x z : Fin 4→Spatial) (u t : Fin 4→ℝ) :
    0≤exchangeHalfVariance d V x z u t :=
  div_nonneg (tsum_nonneg fun k => integral_nonneg (UV.ClosedReturn.freq_nonneg _ _ _ _ _ k)) (by positivity)

theorem meas_maxwell (d V : ℝ) {x z : Ω → Fin 4 → Spatial} {u t : Ω → Fin 4 → ℝ}
    (mx : ∀ i, Measurable fun q => x q i) (mz : ∀ i, Measurable fun q => z q i)
    (mu : ∀ i, Measurable fun q => u q i) (mt : ∀ i, Measurable fun q => t q i) :
    Measurable (fun q => exchangeHalfVariance d V (x q) (z q) (u q) (t q)) := by
  let f (k) (q : Ω) := ∫ ν,exchangeFrequency d (x q) (z q) (u q) (t q) k ν
  have nn (k) (q : Ω) : 0≤f k q := integral_nonneg (UV.ClosedReturn.freq_nonneg _ _ _ _ _ k)
  have m (k) : Measurable (f k) := by
    have h : Measurable (fun p : Ω × ℝ =>
        exchangeFrequency d (x p.1) (z p.1) (u p.1) (t p.1) k p.2) := by
      dsimp only [exchangeFrequency,exchangeCurrent]
      split
      · exact measurable_const
      · apply Measurable.div_const
        apply Measurable.mul _ (by fun_prop)
        apply Measurable.pow_const
        apply Measurable.norm
        apply Finset.measurable_sum
        intro i _
        exact UV.ClosedReturn.current_measurable _ ((mx i).comp measurable_fst) ((mz i).comp measurable_fst)
          ((mu i).comp measurable_fst) ((mt i).comp measurable_fst) measurable_snd
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  apply Measurable.div_const
  convert (Measurable.ennreal_tsum (fun k => (m k).ennreal_ofReal)).ennreal_toReal using 1
  funext q
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (nn k q)).symm

theorem gauss_mode_nn (δ : Fin 3→ℝ) (r : ℝ) (x z : Fin 2→Spatial) (k : OrderedHopWinding) :
    0≤exchangeGaussMode δ r x z k := by unfold exchangeGaussMode; split <;> positivity

theorem gauss_nn {V : ℝ} (hV : 0<V) (δ : Fin 3→ℝ) (r : ℝ) (x z : Fin 2→Spatial) :
    0≤exchangeGaussEnergy δ V r x z :=
  div_nonneg (tsum_nonneg (gauss_mode_nn ..)) hV.le

theorem meas_gauss (δ : Fin 3→ℝ) (V : ℝ) {X : Ω→ℝ}
    {x z : Ω→Fin 2→Spatial} (mX : Measurable X)
    (mx : ∀ i,Measurable fun t => x t i) (mz : ∀ i,Measurable fun t => z t i) :
    Measurable (fun t => exchangeGaussEnergy δ V (X t) (x t) (z t)) := by
  have m (k) : Measurable (fun t => exchangeGaussMode δ (X t) (x t) (z t) k) := by
    by_cases hk : k=0 <;> simp only [exchangeGaussMode,hk,if_true,if_false,pairCharge,twoBandDisplacementWave] <;> fun_prop
  apply Measurable.div_const
  have ms := (Measurable.ennreal_tsum (fun k => (m k).ennreal_ofReal)).ennreal_toReal
  convert ms using 1
  funext t
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (gauss_mode_nn ..)).symm

end UV.BandExchange

end

/-! A square-integrable time and radial majorant. The two returns may share the entire radial path. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open UV.OpticalCurrentCone

theorem end_moment (hT : 0<T) :
    Integrable (fun q : SwitchRadial T => q.2.val q.1.2 ^ (-(9/2):ℝ)) (switchLaw hT) := by
  letI := neutral_continuous_radial_probability hT
  have h : Continuous (fun q : SwitchRadial T => q.2.val q.1.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.snd)
  have j (s : ℝ) : Measurable (fun p : RadialHistory T => p.val s) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have mr : Measurable (fun r : ℝ => r ^ (-(9/2):ℝ)) := by fun_prop
  unfold switchLaw
  rw [integrable_prod_iff (mr.comp h.measurable).aestronglyMeasurable]
  constructor
  · apply ae_of_all
    intro s
    have i := exchange_stationary_inverse (q:=9/2) (by norm_num)
    rw [←neutral_continuous_radial_marginal hT s.2] at i
    exact (integrable_map_measure mr.aestronglyMeasurable (j s.2).aemeasurable).mp i
  · apply (integrable_const (∫ r : ℝ, ‖r ^ (-(9/2):ℝ)‖ ∂quarticRadiusLaw neutralChargeDensity)).congr
    apply ae_of_all
    intro s
    rw [←neutral_continuous_radial_marginal hT s.2]
    exact integral_map (j s.2).aemeasurable mr.norm.aestronglyMeasurable

theorem split_square {u z : ℝ} (hu : 0<u) (hz : 0≤z) :
    (u⁻¹^2*z)^2 ≤ u ^ (-(9/2):ℝ) + u⁻¹^2*z^10 := by
  let a := u ^ (-(9/2):ℝ)
  let b := u⁻¹^2*z^10
  have pa : 0≤a := by unfold a; positivity
  have pb : 0≤b := by unfold b; positivity
  have e : a^4=(u⁻¹)^18 := by
    unfold a
    rw [←Real.rpow_natCast,←Real.rpow_mul hu.le,show -(9/2:ℝ)*(↑(4:ℕ):ℝ)=-(↑(18:ℕ):ℝ) by norm_num,
      Real.rpow_neg hu.le,Real.rpow_natCast,inv_pow]
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (add_nonneg pa pb)
  calc
    _ = a^4*b := by rw [e]; unfold b; ring
    _ ≤ (a+b)^4*(a+b) := mul_le_mul (pow_le_pow_left₀ pa (le_add_of_nonneg_right pb) _)
      (le_add_of_nonneg_left pa) pb (by positivity)
    _ = _ := by ring

def strength (a : ℝ) (n : ℕ) (q : SwitchRadial T) (R : ℝ) :=
  (q.2.val q.1.2)⁻¹^2 * ((R^2)^n * exp (-(a*switchAction q.1.1 q.1.2 q.2)))

theorem square_majorant (hT : 0<T) {a : ℝ} (ha : 0<a) (n : ℕ) :
    ∃ H : SwitchRadial T → ℝ, Integrable H (switchLaw hT) ∧
      ∀ᵐ q ∂switchLaw hT, q.1∈returnTimes T ∧ (∀ v∈Icc 0 T,q.2.val v≤1) ∧
      ∃ R : ℝ,Controlled q.1.1 q.1.2 q.2 R ∧ (strength a n q R)^2 ≤ H q := by
  obtain ⟨B,iB,hB⟩ := radial_majorant hT (show 0<10*a by positivity) (n*10)
  refine ⟨_,(end_moment hT).add iB,?_⟩
  filter_upwards [hB] with q h
  obtain ⟨slab,wall,R,ok,pay⟩ := h
  refine ⟨slab,wall,R,ok,?_⟩
  have hu := q.2.property _ (switch_times slab).2
  unfold strength
  apply (split_square hu (by positivity)).trans
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) pay)
  rw [mul_pow,pow_mul,←Real.exp_nat_mul]
  push_cast
  ring_nf

end UV.BandExchange

end

/-! Chronological direct histories on one path, with separate base points, lifted displacements and windings. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

abbrev TwinTimes := ReturnTimes × ReturnTimes
abbrev TwinRadial (T : ℝ) := TwinTimes × RadialHistory T
abbrev TwinMarks := ReturnMarks × ReturnMarks
abbrev Twin (T : ℝ) := TwinRadial T × TwinMarks

def twinRadial (hT : 0<T) : Measure (TwinRadial T) :=
  ((returnTimeLaw T).prod (returnTimeLaw T)).prod (neutralContinuousRadialLaw hT)
def marks (d : ℝ) : Measure ReturnMarks :=
  Measure.count.prod ((returnCellLaw d).prod volume)
def twinLaw (hT : 0<T) (d : ℝ) : Measure (Twin T) :=
  (twinRadial hT).prod ((marks d).prod (marks d))

def leftRad (q : TwinRadial T) : SwitchRadial T := (q.1.1,q.2)
def rightRad (q : TwinRadial T) : SwitchRadial T := (q.1.2,q.2)
def left (q : Twin T) : ReturnHistory T := (leftRad q.1,q.2.1)
def right (q : Twin T) : ReturnHistory T := (rightRad q.1,q.2.2)

@[fun_prop] theorem left_meas : Measurable (@left T) := by
  unfold left leftRad
  fun_prop

@[fun_prop] theorem right_meas : Measurable (@right T) := by
  unfold right rightRad
  fun_prop

instance twinFinite (hT : 0<T) : IsFiniteMeasure (twinRadial hT) := by
  haveI := neutral_continuous_radial_probability hT
  unfold twinRadial
  infer_instance

instance markSigma (d : ℝ) : SigmaFinite (marks d) := by
  unfold marks
  infer_instance

theorem radLifts (hT : 0<T) :
    (∀ H : SwitchRadial T→ℝ,Integrable H (switchLaw hT) →
      Integrable (fun q => H (leftRad q)+H (rightRad q)) (twinRadial hT)) ∧
    (∀ P : SwitchRadial T → Prop, (∀ᵐ q ∂switchLaw hT, P q) →
      ∀ᵐ q ∂twinRadial hT, P (leftRad q) ∧ P (rightRad q)) := by
  haveI := neutral_continuous_radial_probability hT
  let µ := returnTimeLaw T
  let ν := neutralContinuousRadialLaw hT
  let swap : TwinRadial T → TwinRadial T := Prod.map Prod.swap id
  have sw : MeasurePreserving swap (twinRadial hT) (twinRadial hT) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)
  have a := measurePreserving_prodAssoc µ µ ν
  constructor
  · intro H i
    have h : Integrable (fun q => H (rightRad q)) (twinRadial hT) :=
      a.integrable_comp_of_integrable (i.comp_snd µ)
    exact (sw.integrable_comp_of_integrable h).add h
  · intro P he
    have h : ∀ᵐ q ∂twinRadial hT, P (rightRad q) :=
      a.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae he)
    exact (sw.quasiMeasurePreserving.ae h).and h

def size (d : ℝ) (q : ReturnHistory T) :=
  1+returnCost d q+(‖firstLift q‖+‖lastLift d q‖)

theorem size_one (hd : 0<d) (q : ReturnHistory T) : 1≤size d q :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right ((return_cost_data hd).2 q)) (by positivity)

theorem size_meas (hd : 0<d) : Measurable (@size T d) :=
  (measurable_const.add (return_cost_data hd).1).add
    (firstLift_continuous.measurable.norm.add (lastLift_measurable d).norm)

def factor (d κ m a : ℝ) (n : ℕ) (q : ReturnHistory T) :=
  returnWeight κ m d q * exp (-(a * switchAction q.1.1.1 q.1.1.2 q.1.2)) * size d q ^ n

theorem factor_nonneg (hd : 0<d) (κ m a : ℝ) (n : ℕ) (q : ReturnHistory T) :
    0≤factor d κ m a n q :=
  mul_nonneg (mul_nonneg (return_weight_nonneg ..) (exp_nonneg _))
    (pow_nonneg (zero_le_one.trans (size_one hd _)) _)

theorem factor_meas (hd : 0<d) (κ m : ℝ) (ℓ : ℤ) (n : ℕ) :
    Measurable (@factor T d κ m ((ℓ:ℝ)^2) n) :=
  ((return_weight_measurable _ _ _).mul (switch_kill_meas ℓ)).mul ((size_meas hd).pow_const n)

end UV.BandExchange

end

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

def slab (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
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

end

/-! The off-diagonal Coulomb terms are retained. A pointwise bound by two isolated energies follows only after squaring the sum of charges. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.charge_square from UV.SwitchedCoulombSewing

theorem doubled_gauss {δ : Fin 3→ℝ} {V r : ℝ} (hd : 0<d) (spacing : ∀ i,d≤δ i)
    (hV : 0<V) (hr : 0<r) (x z : Fin 2→Spatial) :
    exchangeGaussEnergy δ V r x z ≤
      2*(coulombEnergy δ V r (z 0)+coulombEnergy δ V r (z 1)) := by
  let E := fun i => coulombMode δ r (z i)
  have h i := coulomb_energy_bound hd spacing hV hr (z i)
  have bd (k) : exchangeGaussMode δ r x z k ≤ 2*(E 0 k+E 1 k) := by
    by_cases hk : k=0
    · simp [exchangeGaussMode,E,coulombMode,hk]
    let p := orderedTorusMomentum δ k
    let Q := fun i => pairCharge p (x i) (z i) r
    have sum := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Q 0) (Q 1)) 2
    have bound : ‖Q 0+Q 1‖^2≤2*(‖Q 0‖^2+‖Q 1‖^2) := by nlinarith only [sum,sq_nonneg (‖Q 0‖-‖Q 1‖)]
    have cut := div_le_div_of_nonneg_right bound (show 0≤2*‖p‖^2 by positivity)
    simp only [Q,charge_square] at cut
    simp only [exchangeGaussMode,E,coulombMode,if_neg hk]
    apply cut.trans_eq
    dsimp only [p]; ring
  have sm := ((h 0).1.add (h 1).1).mul_left (2:ℝ)
  have s := sm.of_nonneg_of_le (gauss_mode_nn δ r x z) bd
  have est := s.tsum_le_tsum bd sm
  rw [tsum_mul_left,(h 0).1.tsum_add (h 1).1] at est
  have cost := div_le_div_of_nonneg_right est hV.le
  have eg : (2*((∑' k,E 0 k)+(∑' k,E 1 k)))/V =
      2*(coulombEnergy δ V r (z 0)+coulombEnergy δ V r (z 1)) := by dsimp [E,coulombEnergy]; ring
  rw [eg] at cost
  exact cost

def active (q : ReturnHistory T) (v : ℝ) : Spatial := (span q).indicator (fun _ => firstLift q) v

def pairStart (q : Twin T) (_ : ℝ) : Fin 2 → Spatial := ![(left q).2.2.1,(right q).2.2.1]
def pairStep (q : Twin T) (v : ℝ) : Fin 2 → Spatial := ![active (left q) v,active (right q) v]

theorem active_meas : Measurable (Function.uncurry (@active T)) :=
  (firstLift_continuous.measurable.comp measurable_fst).indicator meas_span

def gaussAction (d V : ℝ) (p : RadialHistory T) (x z : ℝ→Fin 2→Spatial) :=
  ∫ v,exchangeGaussEnergy (fun _=>d) V (p.val v) (x v) (z v) ∂slab T

theorem meas_gaussAction (d V : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {p : Ω→RadialHistory T} {x z : Ω→ℝ→Fin 2→Spatial} (mp : Measurable p)
    (mx : ∀ i,Measurable fun q : Ω×ℝ => x q.1 q.2 i)
    (mz : ∀ i,Measurable fun q : Ω×ℝ => z q.1 q.2 i) :
    Measurable (fun q => gaussAction d V (p q) (x q) (z q)) := by
  have ev : Continuous (fun q : RadialHistory T × ℝ => q.1.val q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have mv : Measurable (fun q : Ω×ℝ => (p q.1).val q.2) :=
    ev.measurable.comp ((mp.comp measurable_fst).prodMk measurable_snd)
  exact (meas_gauss (fun _=>d) V (x:=Function.uncurry x) (z:=Function.uncurry z) mv mx mz
    ).stronglyMeasurable.integral_prod_right'.measurable

theorem gaussAction_nn (d : ℝ) {V : ℝ} (hV : 0<V) (p : RadialHistory T) (x z : ℝ→Fin 2→Spatial) :
    0≤gaussAction d V p x z :=
  integral_nonneg fun _ => gauss_nn hV _ _ _ _

theorem gauss_sewing {V : ℝ} (hT : 0<T) (hd : 0<d) (hV : 0<V)
    (p : RadialHistory T) (x z : ℝ→Fin 2→Spatial)
    (mx : ∀ i,Measurable fun v => x v i) (mz : ∀ i,Measurable fun v => z v i) :
    let δ := fun _ : Fin 3=>d
    let X := fun v => |p.val v|
    let f := fun v => exchangeGaussEnergy δ V (p.val v) (x v) (z v)
    Integrable f (slab T) ∧
    HasSum (fun k => (∫ ν,exchangeGaussSpectrum δ 0 T X
      (fun i v => x v i) (fun i v => z v i) k ν)/(2*π)/V) (gaussAction d V p x z) := by
  intro δ X f
  have pos (v : ℝ) (hv : v∈Icc 0 T) := p.property v hv
  have j : IntegrableOn (fun v => |p.val v|⁻¹) (Ioc 0 T) :=
    (p.val.continuous.abs.continuousOn.inv₀
      (fun v hv => (abs_pos.mpr (pos v hv).ne').ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have depth : ∀ᵐ v ∂slab T,0<p.val v := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with v hv
    exact pos v (Ioc_subset_Icc_self hv)
  obtain ⟨i,e⟩ := exchange_gauss_occupation hd hV hT X (fun i v => x v i) (fun i v => z v i)
    p.val.continuous.measurable.abs mx mz (fun _ => abs_nonneg _)
    (depth.mono fun v hv => abs_pos.mpr hv.ne') j
  have eqn : (fun v => exchangeGaussEnergy δ V (X v) (x v) (z v)) =ᵐ[slab T] f := by
    filter_upwards [depth] with v hv
    dsimp only [X,f]
    rw [abs_of_pos hv]
  exact ⟨i.congr eqn,(integral_congr_ae eqn) ▸ e⟩

end UV.BandExchange

end

/-! Keep the absolute time phases when adding two pairs. Translation cancels only inside a single squared norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

abbrev Mode := OrderedHopWinding × ℝ
def spectralMeasure : Measure Mode := Measure.count.prod volume

def pairSpec (d : ℝ) (q : ReturnHistory T) (a : Mode) :=
  pairCurrentSpectrum (fun _ => d) (firstR q) (lastR q) 0
    (q.1.1.2-q.1.1.1) q.2.2.1 (firstLift q) (lastLift d q) a.1 a.2 / (2*π)

def linkPair (d : ℝ) (q : ReturnHistory T) (p : Spatial) (ν : ℝ) :=
  chordCurrent p q.2.2.1 (firstLift q) (firstR q) q.1.1.1 ν +
    chordCurrent p (q.2.2.1+firstLift q) (lastLift d q) (lastR q) q.1.1.2 ν

theorem phase (p x z : Spatial) (r s t ν : ℝ) :
    chordCurrent p x z r t ν = Complex.exp ((ν*s:ℝ)*Complex.I) • chordCurrent p x z r (t-s) ν := by
  unfold chordCurrent
  rw [smul_smul]
  congr 1
  have e : Complex.exp ((ν*s:ℝ)*Complex.I)*Complex.exp ((ν*(t-s):ℝ)*Complex.I)=
      Complex.exp ((ν*t:ℝ)*Complex.I) := by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [←e]
  ring

theorem pair_translate (d : ℝ) (q : ReturnHistory T) (a : Mode) :
    let p := orderedTorusMomentum (fun _ => d) a.1
    pairSpec d q a = (if a.1=0 then 0 else ‖linkPair d q p a.2‖^2 *
      (a.2^2+‖p‖^2)⁻¹)/(2*π) := by
  intro p
  unfold pairSpec pairCurrentSpectrum linkPair
  rw [phase p _ _ _ q.1.1.1 q.1.1.1,phase p _ _ _ q.1.1.1 q.1.1.2,
    sub_self,←smul_add,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]

def onSlab (q : ReturnHistory T) := q.1.1∈returnTimes T

theorem pair_integral (hd : 0<d) (q : ReturnHistory T) (h : onSlab q) :
    Integrable (pairSpec d q) spectralMeasure ∧
      (∫ a,pairSpec d q a ∂spectralMeasure)/(2*(2*π/d)^3)=returnPhoton d q := by
  obtain ⟨hs,ht⟩ := switch_times h
  obtain ⟨i,e⟩ := pair_spectrum_integrable hd (q.1.2.property _ hs) (q.1.2.property _ ht)
    0 (q.1.1.2-q.1.1.1) q.2.2.1 (firstLift q) (lastLift d q)
  exact ⟨i,congrArg (· / (2*(2*π/d)^3)) e⟩

def starts (q : Twin T) : Fin 4 → Spatial :=
  ![(left q).2.2.1,(left q).2.2.1+firstLift (left q),
    (right q).2.2.1,(right q).2.2.1+firstLift (right q)]

def lifts (d : ℝ) (q : Twin T) : Fin 4 → Spatial :=
  ![firstLift (left q),lastLift d (left q),firstLift (right q),lastLift d (right q)]

def atHops (q : Twin T) : Fin 4 → ℝ :=
  ![firstR (left q),lastR (left q),firstR (right q),lastR (right q)]

def timeOrder (q : Twin T) : Fin 4 → ℝ :=
  ![(left q).1.1.1,(left q).1.1.2,(right q).1.1.1,(right q).1.1.2]

def directSpec (d : ℝ) (q : Twin T) (a : Mode) :=
  exchangeFrequency d (starts q) (lifts d q) (atHops q) (timeOrder q) a.1 a.2

theorem spectral_split (d : ℝ) (q : Twin T) (a : Mode) :
    directSpec d q a ≤ 2*(pairSpec d (left q) a+pairSpec d (right q) a) := by
  let p := orderedTorusMomentum (fun _ => d) a.1
  let x := linkPair d (left q) p a.2
  let y := linkPair d (right q) p a.2
  have e : exchangeCurrent p (starts q) (lifts d q) (atHops q) (timeOrder q) a.2=x+y := by
    rw [exchangeCurrent,Fin.sum_univ_four]
    rw [add_assoc]
    rfl
  rw [pair_translate,pair_translate]
  by_cases ha : a.1=0
  · simp [directSpec,exchangeFrequency,ha]
  simp only [directSpec,exchangeFrequency,if_neg ha]
  rw [e]
  change ‖x+y‖^2*(a.2^2+‖p‖^2)⁻¹/(2*π) ≤
    2*(‖x‖^2*(a.2^2+‖p‖^2)⁻¹/(2*π)+‖y‖^2*(a.2^2+‖p‖^2)⁻¹/(2*π))
  have b : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,sq_nonneg (‖x‖-‖y‖)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b
    (show 0≤(a.2^2+‖p‖^2)⁻¹ by positivity)) (by positivity : (0:ℝ)≤2*π)).trans_eq (by ring)

end UV.BandExchange

end

/-! The combined four-current has its physical half-variance and is controlled even when two charged intervals overlap. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def pairPhoton (d : ℝ) (q : Twin T) :=
  exchangeHalfVariance d ((2*π/d)^3) (starts q) (lifts d q) (atHops q) (timeOrder q)

theorem pairPhoton_meas (d : ℝ) : Measurable (@pairPhoton T d) := by
  have ms : Measurable (starts (T:=T)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [starts] <;> fun_prop
  have mz : Measurable (lifts (T:=T) d) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [lifts] <;> fun_prop
  have mu : Measurable (atHops (T:=T)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [atHops] <;> fun_prop
  have mt : Measurable (timeOrder (T:=T)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [timeOrder] <;> fun_prop
  exact meas_maxwell d _ (x:=starts) (z:=lifts d) (u:=atHops) (t:=timeOrder)
    (fun i => (measurable_pi_apply i).comp ms) (fun i => (measurable_pi_apply i).comp mz)
    (fun i => (measurable_pi_apply i).comp mu) (fun i => (measurable_pi_apply i).comp mt)

def valid (q : Twin T) := onSlab (left q) ∧ onSlab (right q)

theorem depths_pos (q : Twin T) (hq : valid q) (i : Fin 4) : 0<atHops q i := by
  obtain ⟨s₀,t₀⟩ := switch_times hq.1
  obtain ⟨s₁,t₁⟩ := switch_times hq.2
  fin_cases i
  · exact (left q).1.2.property _ s₀
  · exact (left q).1.2.property _ t₀
  · exact (right q).1.2.property _ s₁
  · exact (right q).1.2.property _ t₁

theorem pair_photon_bound (hd : 0<d) (q : Twin T) (hq : valid q) :
    Integrable (directSpec d q) spectralMeasure ∧
    (∫ a,directSpec d q a ∂spectralMeasure)/(2*(2*π/d)^3)=pairPhoton d q ∧
    pairPhoton d q ≤ 2*(returnPhoton d (left q)+returnPhoton d (right q)) := by
  obtain ⟨i,_,e⟩ := exchange_frequency_mass hd
    (show 0<Finset.univ.inf' Finset.univ_nonempty (atHops q) from
      (Finset.lt_inf'_iff ..).mpr fun j _ => depths_pos q hq j)
    (starts q) (lifts d q) (atHops q) (timeOrder q)
    (fun j => Finset.inf'_le _ (Finset.mem_univ j))
  have eqn : (∫ a,directSpec d q a ∂spectralMeasure)/(2*(2*π/d)^3)=pairPhoton d q :=
    congrArg (· / (2*(2*π/d)^3)) e
  refine ⟨i,eqn,?_⟩
  obtain ⟨j₀,h₀⟩ := pair_integral hd (left q) hq.1
  obtain ⟨j₁,h₁⟩ := pair_integral hd (right q) hq.2
  have v : 0<2*(2*π/d)^3 := by positivity
  have h := integral_mono (show Integrable (directSpec d q) spectralMeasure from i)
    ((j₀.add j₁).const_mul 2) (spectral_split d q)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add j₀ j₁] at h
  rw [←eqn,←h₀,←h₁]
  exact (div_le_div_of_nonneg_right h v.le).trans_eq (by ring)

end UV.BandExchange

end

/-! Bound the full electric action by twice the sum of the two single-return costs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def gaussSingle (d : ℝ) (q : ReturnHistory T) (v : ℝ) :=
  coulombEnergy (fun _=>d) ((2*π/d)^3) (q.1.2.val v) (active q v)

theorem activeSingle (hd : 0<d) (q : ReturnHistory T) (h : onSlab q) :
    Integrable (gaussSingle d q) (slab T) ∧
      (∫ v,gaussSingle d q v ∂slab T)=returnGauss d q := by
  let V := (2*π/d)^3
  let f := fun v => coulombEnergy (fun _=>d) V (q.1.2.val v) (firstLift q)
  have eqn : gaussSingle d q=(span q).indicator f := by
    ext v
    by_cases a : v∈span q
    · simp [gaussSingle,active,f,V,a]
    · simp [gaussSingle,active,a,coulombEnergy,coulombMode]
  have j : IntegrableOn f (span q) := by
    have pos (v : ℝ) (hv : v∈Icc q.1.1.1 q.1.1.2) :=
      q.1.2.property v ⟨h.1.le.trans hv.1,hv.2.trans h.2.2.le⟩
    have i : IntegrableOn (fun v => (q.1.2.val v)⁻¹) (span q) :=
      (q.1.2.val.continuous.continuousOn.inv₀ (fun v hv => (pos v hv).ne')).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have mf : Measurable f := (measurable_coulomb_energy _ _).comp
      (q.1.2.val.continuous.measurable.prodMk measurable_const)
    apply (i.const_mul (26/(V*d^3))).mono' mf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (span q) from measurableSet_Ioc)] with v hv
    have b := (coulomb_energy_bound hd (fun _=>le_rfl) (show 0<V by unfold V; positivity)
      (pos _ (Ioc_subset_Icc_self hv)) (firstLift q)).2
    exact (Real.norm_of_nonneg b.1).le.trans b.2
  rw [eqn]
  exact ⟨span_int q h j,span_integral q h f⟩

def bothGauss (d : ℝ) (q : Twin T) :=
  gaussAction d ((2*π/d)^3) q.1.2 (pairStart q) (pairStep q)

theorem bothGauss_meas (d : ℝ) : Measurable (@bothGauss T d) := by
  apply meas_gaussAction d _ (p:=fun q : Twin T => q.1.2) (x:=pairStart) (z:=pairStep) measurable_fst.snd
  · intro i
    fin_cases i <;> simp [pairStart] <;> fun_prop
  · intro i
    fin_cases i
    · exact active_meas.comp ((left_meas.comp measurable_fst).prodMk measurable_snd)
    · exact active_meas.comp ((right_meas.comp measurable_fst).prodMk measurable_snd)

theorem bothGauss_bound (hd : 0<d) (q : Twin T) (hq : valid q) :
    bothGauss d q ≤ 2*(returnGauss d (left q)+returnGauss d (right q)) := by
  have hv : 0<(2*π/d)^3 := by positivity
  obtain ⟨i₀,a₀⟩ := activeSingle hd (left q) hq.1
  obtain ⟨i₁,a₁⟩ := activeSingle hd (right q) hq.2
  rw [←a₀,←a₁,←integral_add i₀ i₁,←integral_const_mul]
  unfold bothGauss gaussAction
  apply integral_mono_of_nonneg (.of_forall fun _ => gauss_nn hv _ _ _ _) ((i₀.add i₁).const_mul 2)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with v hv'
  exact doubled_gauss hd (fun _=>le_rfl) hv (q.1.2.property _ (Ioc_subset_Icc_self hv'))
    (pairStart q v) (pairStep q v)

def twinCost (d : ℝ) (q : Twin T) := pairPhoton d q + bothGauss d q

theorem twinCost_meas (d : ℝ) : Measurable (@twinCost T d) :=
  (pairPhoton_meas d).add (bothGauss_meas d)

theorem twinCost_nn (hd : 0<d) (q : Twin T) : 0≤twinCost d q :=
  add_nonneg (maxwell_nn (by positivity) ..) (gaussAction_nn _ (by positivity) ..)

theorem twinCost_bound (hd : 0<d) (q : Twin T) (hq : valid q) :
    twinCost d q ≤ 2*(returnCost d (left q)+returnCost d (right q)) := by
  unfold twinCost returnCost
  linarith only [(pair_photon_bound hd q hq).2.2,bothGauss_bound hd q hq]

end UV.BandExchange

end


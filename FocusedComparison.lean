import UV.ExchangeVariance
import UV.ExchangeCoulomb
import UV.ClosedFinishCost
import UV.ExchangeDirectMass
import UV.SwitchedFinishIntegrable
import UV.ExchangeProbe
import UV.SwitchedFinishIncrement
import UV.NeutralTipContinuousPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import UV.ClosedFinishModel
import UV.ExchangeComparison
import UV.SwitchedProbeVariation
import UV.SwitchedFinishJet
import UV.ExchangeConnectedLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import UV.SwitchedFinishResult
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential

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
  div_nonneg (tsum_nonneg (gauss_mode_nn δ r x z)) hV.le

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
  rw [integrable_prod_iff (h.measurable.pow_const (-(9/2):ℝ)).aestronglyMeasurable]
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

theorem split_square {u z : ℝ} (hu : 0<u) :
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
  apply (split_square hu).trans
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
  let μ := returnTimeLaw T
  let ν := neutralContinuousRadialLaw hT
  let swap : TwinRadial T → TwinRadial T := Prod.map Prod.swap id
  have sw : MeasurePreserving swap (twinRadial hT) (twinRadial hT) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)
  have a := measurePreserving_prodAssoc μ μ ν
  constructor
  · intro H i
    have h : Integrable (fun q => H (rightRad q)) (twinRadial hT) :=
      a.integrable_comp_of_integrable (i.comp_snd μ)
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

def onSlab (q : ReturnHistory T) := q.1.1∈returnTimes T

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
    norm_num [U,pairCount,countAt,x,y]
  linarith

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
    simp only [Q,UV.ClosedReturn.charge_square] at cut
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
  refine ⟨Integrable.congr i eqn,?_⟩
  change HasSum _ (∫ v,f v ∂slab T)
  rw [←integral_congr_ae eqn]
  exact e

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

theorem constant_charge {a b V : ℝ} (hd : 0<d) (hv : 0<V)
    (r : C(ℝ,ℝ)) (z : Spatial) (p : ∀ v∈Icc a b,0<r v) :
    IntegrableOn (fun v => coulombEnergy (fun _=>d) V (r v) z) (Ioc a b) := by
  have mf := (measurable_coulomb_energy (fun _=>d) V).comp
    (r.continuous.measurable.prodMk (show Measurable (fun _ : ℝ => z) from measurable_const))
  have i : IntegrableOn (fun v => (r v)⁻¹) (Ioc a b) :=
    (r.continuous.continuousOn.inv₀ (fun v hv => (p v hv).ne')).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  apply (i.const_mul (26/(V*d^3))).mono' mf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with v h
  have w := (coulomb_energy_bound (δ:=fun _ => d) hd (fun _=>le_rfl) hv (p _ (Ioc_subset_Icc_self h)) z).2
  exact (Real.norm_of_nonneg w.1).le.trans w.2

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
    exact constant_charge hd (show 0<V by unfold V; positivity) q.1.2.val (firstLift q) pos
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

/-! Products of arbitrary marked direct-return envelopes remain integrable even for overlapping charged intervals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

theorem factor_bound (hd : 0<d) (hk : 0<κ) (hm : 0<m) (a : ℝ) (n : ℕ) :
    ∃ G : ReturnMarks → ℝ, Integrable G (marks d) ∧
    ∀ q : ReturnHistory T, q.1.1∈returnTimes T →
    (∀ v∈Icc 0 T,q.1.2.val v≤1) → ∀ R, Controlled q.1.1.1 q.1.1.2 q.1.2 R →
      0≤G q.2 ∧ factor d κ m a n q ≤ G q.2*strength a n q.1 R := by
  obtain ⟨D,hD,c⟩ := switch_cost_bound (T:=T) hd
  obtain ⟨G,iG,g⟩ := heat_envelope (T:=T) hd hk hm (3*n)
  refine ⟨_,iG.const_mul ((3+D)^n),?_⟩
  intro q slab wall R h
  have hs := switch_times slab
  obtain ⟨hF,len,cost⟩ := c q slab wall R h
  obtain ⟨pg,hg⟩ := g q slab ⟨q.1.2.property _ hs.1,wall _ hs.1⟩
    ⟨q.1.2.property _ hs.2,wall _ hs.2⟩
  let F := chartEnergy d q
  have hR := h.1
  have e : F≤F^3*R^2 := (le_self_pow₀ hF (by decide : (3:ℕ)≠0)).trans
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hF) _) (one_le_pow₀ hR))
  have sz : size d q ≤ (3+D)*F^3*R^2 := by
    unfold size
    unfold F at *
    linarith only [cost,e,hF,len]
  let K := exp (-(a*switchAction q.1.1.1 q.1.1.2 q.1.2))
  have pK : 0≤K := exp_nonneg _
  have w := return_weight_nonneg κ m d q
  refine ⟨mul_nonneg (by positivity) pg,?_⟩
  calc
    _ ≤ returnWeight κ m d q*K*((3+D)*F^3*R^2)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (size_one hd q)) sz _)
        (mul_nonneg w pK)
    _ = ((3+D)^n*((R^2)^n*K)) * (returnWeight κ m d q*F^(3*n)) := by simp only [mul_pow]; ring
    _ ≤ ((3+D)^n*((R^2)^n*K)) * (G q.2 * (lastR q)⁻¹^2) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by dsimp [strength,lastR,K]; ring

theorem twin_envelope (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    {ℓ : ℤ} (hl : ℓ≠0) (n : ℕ) :
    Integrable (fun q => factor d κ m ((ℓ:ℝ)^2) n (left q) *
      factor d κ m ((ℓ:ℝ)^2) n (right q)) (twinLaw hT d) := by
  have ha : 0<(ℓ:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hl)
  obtain ⟨H,iH,hH⟩ := square_majorant hT ha n
  obtain ⟨G,iG,g⟩ := factor_bound (T:=T) hd hk hm ((ℓ:ℝ)^2) n
  let f := factor (T:=T) d κ m ((ℓ:ℝ)^2) n
  have mf : Measurable f := factor_meas hd _ _ _ _
  apply (((radLifts hT).1 H iH).mul_prod (iG.mul_prod iG)).mono'
    (((mf.comp left_meas).mul (mf.comp right_meas)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((radLifts hT).2 _ hH)] with q hq
  obtain ⟨⟨s₀,w₀,R₀,c₀,b₀⟩,s₁,w₁,R₁,c₁,b₁⟩ := hq
  obtain ⟨p₀,t₀⟩ := g (left q) s₀ w₀ R₀ c₀
  obtain ⟨p₁,t₁⟩ := g (right q) s₁ w₁ R₁ c₁
  let U := strength ((ℓ:ℝ)^2) n (leftRad q.1) R₀
  let V := strength ((ℓ:ℝ)^2) n (rightRad q.1) R₁
  have nn (p : ReturnHistory T) : 0≤f p := factor_nonneg hd ..
  have major : U*V ≤ H (leftRad q.1) + H (rightRad q.1) := by
    change U^2 ≤ _ at b₀
    change V^2 ≤ _ at b₁
    nlinarith only [b₀,b₁,sq_nonneg (U-V),sq_nonneg U,sq_nonneg V]
  change ‖f (left q)*f (right q)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (nn _) (nn _))]
  calc
    _ ≤ G (left q).2*U * (G (right q).2*V) := mul_le_mul t₀ t₁ (nn _) ((nn _).trans t₀)
    _ = U*V*(G (left q).2 * G (right q).2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right major (mul_nonneg p₀ p₁)

end UV.BandExchange

end

/-! Both insertions are evaluated on the oriented four-chord current of a common transverse probe. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ}

def pairRead (hT : 0<T) (d : ℝ) (B : SlabProbe T) (q : ReturnHistory T) :=
  probeChord (2*π/d) B (projIcc 0 T hT.le q.1.1.1) (firstR q) q.2.2.1 (firstLift q) +
  probeChord (2*π/d) B (projIcc 0 T hT.le q.1.1.2) (lastR q)
    (q.2.2.1+firstLift q) (lastLift d q)

def twinRead (hT : 0<T) (d : ℝ) (B : SlabProbe T) (q : Twin T) :=
  pairRead hT d B (left q)+pairRead hT d B (right q)

theorem pairRead_meas (hT : 0<T) (d : ℝ) (B : SlabProbe T) : Measurable (pairRead hT d B) := by
  have mp := (continuous_projIcc (h:=hT.le)).measurable
  have b : Measurable (fun q : ReturnHistory T => q.2.2.1) := measurable_snd.snd.fst
  have c := (probe_chord_continuous (2*π/d) B).measurable
  exact (c.comp (((mp.comp measurable_fst.fst.fst).prodMk firstR_continuous.measurable).prodMk
    (b.prodMk firstLift_continuous.measurable))).add
    (c.comp (((mp.comp measurable_fst.fst.snd).prodMk lastR_continuous.measurable).prodMk
      ((b.add firstLift_continuous.measurable).prodMk (lastLift_measurable d))))

theorem twinRead_meas (hT : 0<T) (d : ℝ) (B : SlabProbe T) : Measurable (twinRead hT d B) :=
  ((pairRead_meas hT d B).comp left_meas).add ((pairRead_meas hT d B).comp right_meas)

theorem read_cap (hT : 0<T) (hd : 0<d) (B : SlabProbe T) (q : ReturnHistory T) :
    |pairRead hT d B q|≤‖B‖*size d q := by
  unfold pairRead
  apply (abs_add_le ..).trans
  apply (add_le_add (probe_chord_bound ..) (probe_chord_bound ..)).trans
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg zero_le_one ((return_cost_data hd).2 _))) (norm_nonneg _)

theorem size_sum_cap (hd : 0<d) (q : Twin T) :
    size d (left q)+size d (right q)≤2*(size d (left q)*size d (right q)) := by
  have a := size_one hd (left q)
  have b := size_one hd (right q)
  linarith only [le_mul_of_one_le_left (zero_le_one.trans b) a,
    le_mul_of_one_le_right (zero_le_one.trans a) b]

theorem twinRead_cap (hT : 0<T) (hd : 0<d) (B : SlabProbe T) (q : Twin T) :
    |twinRead hT d B q|≤ 2*‖B‖*(size d (left q)*size d (right q)) := by
  unfold twinRead
  apply (abs_add_le ..).trans
  apply (add_le_add (read_cap hT hd B _) (read_cap hT hd B _)).trans
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left (size_sum_cap hd q) (norm_nonneg _)).trans_eq (by ring)

theorem twinCost_cap (hd : 0<d) (q : Twin T) (h : valid q) :
    twinCost d q ≤ 4*(size d (left q)*size d (right q)) := by
  have e (p : ReturnHistory T) : returnCost d p ≤ size d p :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
  linarith only [twinCost_bound hd q h,e (left q),e (right q),size_sum_cap hd q]

theorem twin_valid (hT : 0<T) (d : ℝ) : ∀ᵐ q ∂twinLaw hT d, valid q := by
  have h : ∀ᵐ q ∂switchLaw hT, q.1∈returnTimes T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (return_times_meas T))
  exact Measure.quasiMeasurePreserving_fst.ae ((radLifts hT).2 _ h)

end UV.BandExchange

end

/-! Absolute direct terms at every electric order, every number of marks and each chronological restriction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ}

def dirWeight (d κ m : ℝ) (ℓ : ℤ) (q : Twin T) :=
  returnWeight κ m d (left q)*returnWeight κ m d (right q) * exp (-((ℓ:ℝ)^2 * bothAng q))
def dirTerm (hT : 0<T) (d κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T) (n j : ℕ) (q : Twin T) :=
  dirWeight d κ m ℓ q * twinCost d q^n * twinRead hT d B q^j

theorem dirWeight_nn (d κ m : ℝ) (ℓ : ℤ) (q : Twin T) : 0≤dirWeight d κ m ℓ q :=
  mul_nonneg (mul_nonneg (return_weight_nonneg ..) (return_weight_nonneg ..)) (exp_nonneg _)

theorem dirWeight_meas (d κ m : ℝ) (ℓ : ℤ) : Measurable (@dirWeight T d κ m ℓ) := by
  have ma : Measurable (@bothAng T) := meas_ang (N:=pairCount) measurable_fst.snd pairCount_meas
  exact (((return_weight_measurable _ _ _).comp left_meas).mul
    ((return_weight_measurable _ _ _).comp right_meas)).mul (measurable_const.mul ma).neg.exp

theorem dirTerm_meas (hT : 0<T) (d κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T) (n j : ℕ) :
    Measurable (dirTerm hT d κ m ℓ B n j) :=
  ((dirWeight_meas d κ m ℓ).mul ((twinCost_meas d).pow_const n)).mul ((twinRead_meas hT d B).pow_const j)

theorem direct_major (hT : 0<T) (hd : 0<d) (κ m : ℝ) (ℓ : ℤ)
    (B : SlabProbe T) (n j : ℕ) (q : Twin T) (hq : valid q) :
    ‖dirTerm hT d κ m ℓ B n j q‖ ≤
      (4^n*(2*‖B‖)^j) * (factor d κ m ((ℓ:ℝ)^2) (n+j) (left q) *
        factor d κ m ((ℓ:ℝ)^2) (n+j) (right q)) := by
  let a := (ℓ:ℝ)^2
  let w := fun x : ReturnHistory T => returnWeight κ m d x * exp (-(a*oneAction x))
  have cap : dirWeight d κ m ℓ q ≤ w (left q)*w (right q) := by
    have b : -(a*bothAng q) ≤ -(a*oneAction (left q)) + -(a*oneAction (right q)) := by
      linarith only [mul_le_mul_of_nonneg_left (both_lower q hq) (show 0≤a from sq_nonneg _)]
    have h := exp_le_exp.mpr b
    rw [exp_add] at h
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (return_weight_nonneg κ m d (left q))
      (return_weight_nonneg κ m d (right q)))).trans_eq (by unfold w; ring)
  have hn := twinCost_nn hd q
  have p := dirWeight_nn d κ m ℓ q
  unfold dirTerm
  rw [norm_mul,norm_mul,Real.norm_of_nonneg p,norm_pow,Real.norm_of_nonneg hn,norm_pow,Real.norm_eq_abs]
  apply (mul_le_mul (mul_le_mul cap (pow_le_pow_left₀ hn (twinCost_cap hd q hq) n)
    (pow_nonneg hn n) (p.trans cap)) (pow_le_pow_left₀ (abs_nonneg _) (twinRead_cap hT hd B q) j)
    (pow_nonneg (abs_nonneg _) _) (mul_nonneg (p.trans cap)
      ((pow_nonneg hn n).trans (pow_le_pow_left₀ hn (twinCost_cap hd q hq) n)))).trans_eq
  dsimp only [factor,w,oneAction,a]
  ring

theorem direct_integrable (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    {ℓ : ℤ} (hl : ℓ≠0) (B : SlabProbe T) (n j : ℕ) :
    Integrable (dirTerm hT d κ m ℓ B n j) (twinLaw hT d) := by
  apply ((twin_envelope hT hd hk hm hl (n+j)).const_mul (4^n*(2*‖B‖)^j)).mono'
    (dirTerm_meas ..).aestronglyMeasurable
  exact (twin_valid hT d).mono (direct_major hT hd κ m ℓ B n j)

theorem direct_restrict (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    {ℓ : ℤ} (hl : ℓ≠0) (B : SlabProbe T) (n j : ℕ) (S : Set (Twin T)) :
    IntegrableOn (dirTerm hT d κ m ℓ B n j) S (twinLaw hT d) :=
  (direct_integrable hT hd hk hm hl B n j).integrableOn

end UV.BandExchange

end

/-! Apply the stationary increment theorem to every edge of the continuous dyadic grid. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
private local instance : MeasurableSpace C(ℝ,ℝ) := borel _
private local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def gridTime (T : ℝ) (n i : ℕ) := T-T*(i:ℝ)/(2:ℝ)^n

def edgeRead {T : ℝ} (n i : ℕ) (r : RadialHistory T) :=
  (r.val (gridTime T n (i+1)),r.val (gridTime T n i))

theorem meas_read {T : ℝ} (s : ℝ) : Measurable (fun r : RadialHistory T => r.val s) :=
  ((continuous_eval_const s).comp continuous_subtype_val).measurable

theorem meas_edge {T : ℝ} (n i : ℕ) : Measurable (edgeRead (T:=T) n i) :=
  (meas_read _).prodMk (meas_read _)

theorem gridTime_mem {T : ℝ} (hT : 0<T) (n i : ℕ) (hi : i≤2^n) : gridTime T n i ∈ Icc 0 T := by
  have a : (i:ℝ)≤2^n := by exact_mod_cast hi
  unfold gridTime
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left a hT.le)),
    sub_le_self _ (by positivity)⟩

theorem grid_gap {T : ℝ} (hT : 0<T) (n i : ℕ) :
    |gridTime T n (i+1)-gridTime T n i|=T/2^n := by
  rw [abs_sub_comm,show gridTime T n i-gridTime T n (i+1)=T/2^n by
    unfold gridTime; push_cast; ring]
  exact abs_of_pos (by positivity)

theorem scale_identity {T : ℝ} (hT : 0<T) (n i : ℕ) (r : RadialHistory T) (m : ℕ) :
    (|(edgeRead n i r).1-(edgeRead n i r).2| / (3/4:ℝ)^n)^(2*m) =
      radialRatio (gridTime T n i) (gridTime T n (i+1)) r ^ m * (T^m*((8/9:ℝ)^m)^n) := by
  have e : ((8/9:ℝ)^m)^n = (((2*(3/4:ℝ)^2)^n)^m)⁻¹ := by
    rw [←inv_pow,←inv_pow,←pow_mul,Nat.mul_comm m n,pow_mul]
    norm_num
  rw [e,radialRatio,grid_gap hT,pow_mul,div_pow,sq_abs]
  unfold edgeRead
  simp only [mul_pow,div_pow,←pow_mul]
  field_simp
  ring

def mesh : ℝ := 3/4
theorem mesh_pos : 0<mesh := by norm_num [mesh]

def scaled {T : ℝ} (n i : ℕ) (r : RadialHistory T) :=
  |(edgeRead n i r).1-(edgeRead n i r).2| / mesh^n

theorem meas_scaled {T : ℝ} (n i : ℕ) : Measurable (scaled (T:=T) n i) :=
  (((meas_edge n i).fst.sub (meas_edge n i).snd).abs).div_const _

theorem scaled_nonneg {T : ℝ} (n i : ℕ) (r : RadialHistory T) : 0≤scaled n i r :=
  div_nonneg (abs_nonneg _) (pow_nonneg mesh_pos.le _)

theorem edge_moment {T : ℝ} (hT : 0<T) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ n i : ℕ, i<2^n →
      Integrable (fun r => scaled n i r^(2*m)) (neutralContinuousRadialLaw hT) ∧
      (∫ r,scaled n i r^(2*m) ∂neutralContinuousRadialLaw hT) ≤ C*((8/9:ℝ)^m)^n := by
  obtain ⟨C,hC,bound⟩ := neutral_increment_moments hT m
  refine ⟨C*T^m,by positivity,?_⟩
  intro n i hi
  obtain ⟨j,h⟩ := bound _ (gridTime_mem hT n i hi.le) _ (gridTime_mem hT n (i+1) hi)
  have e : ∀ r : RadialHistory T,scaled n i r^(2*m)=
      radialRatio (gridTime T n i) (gridTime T n (i+1)) r ^ m * (T^m*((8/9:ℝ)^m)^n) := fun r => scale_identity hT n i r m
  simp_rw [e]
  refine ⟨j.mul_const _,?_⟩
  rw [integral_mul_const,mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end UV.BandExchange

end

/-! Geometric summability over the entire dyadic tree yields a common moment majorant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
open scoped ENNReal

def scaleSum {T : ℝ} (m n : ℕ) (r : RadialHistory T) :=
  ∑ i ∈ Finset.range (2^n),scaled n i r^(2*m)

theorem scaleSum_nonneg {T : ℝ} (m n : ℕ) (r : RadialHistory T) : 0≤scaleSum m n r :=
  Finset.sum_nonneg fun i _ => pow_nonneg (scaled_nonneg n i r) _

theorem scaleSum_bound {T : ℝ} (hT : 0<T) {m : ℕ} (hm : 10≤m) :
    (∀ n, Integrable (scaleSum m n) (neutralContinuousRadialLaw hT)) ∧
      Summable (fun n => ∫ r,scaleSum m n r ∂neutralContinuousRadialLaw hT) := by
  obtain ⟨C,hC,h⟩ := edge_moment hT m
  have cap : 2*(8/9:ℝ)^m<1 := by
    have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num) hm
    norm_num at e
    linarith
  have j n i (hi : i ∈ Finset.range (2^n)) := (h n i (Finset.mem_range.mp hi)).1
  refine ⟨fun n => integrable_finset_sum _ (j n),?_⟩
  apply ((summable_geometric_of_lt_one (by positivity) cap).mul_left C).of_nonneg_of_le
    (fun n => integral_nonneg (scaleSum_nonneg m n))
  intro n
  unfold scaleSum
  rw [integral_finset_sum _ (j n)]
  apply (Finset.sum_le_sum (fun i hi => (h n i (Finset.mem_range.mp hi)).2)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_pow]
  push_cast
  exact le_of_eq (by ring)

theorem integrable_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ℕ → Ω → ℝ) (nn : ∀ n x, 0≤F n x) (hi : ∀ n, Integrable (F n) μ)
    (hs : Summable fun n => ∫ x,F n x ∂μ) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ ∀ᵐ x ∂μ, ∀ n,F n x ≤ G x := by
  let g (n : ℕ) (x : Ω) := ENNReal.ofReal (F n x)
  have mg (n : ℕ) : AEMeasurable (g n) μ := (hi n).aemeasurable.ennreal_ofReal
  have h : (∫⁻ x,∑' n,g n x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum mg]
    have e (n : ℕ) : (∫⁻ x,g n x ∂μ) = ENNReal.ofReal (∫ x,F n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (nn n))).symm
    simp_rw [e]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (nn n)) hs]
    exact ENNReal.ofReal_ne_top
  have meas := AEMeasurable.ennreal_tsum mg
  refine ⟨_,integrable_toReal_of_lintegral_ne_top meas h,?_⟩
  filter_upwards [ae_lt_top' meas h] with x hx
  intro n
  have e := ENNReal.toReal_mono hx.ne (ENNReal.le_tsum (f:=fun i => g i x) n)
  simpa only [g,ENNReal.toReal_ofReal (nn n x)] using e

theorem power_majorant {T : ℝ} (hT : 0<T) {m : ℕ} (hm : 10≤m) :
    ∃ G : RadialHistory T → ℝ, Integrable G (neutralContinuousRadialLaw hT) ∧
      ∀ᵐ r ∂neutralContinuousRadialLaw hT, ∀ n i, i<2^n → scaled n i r^(2*m) ≤ G r := by
  obtain ⟨h₁,h₂⟩ := scaleSum_bound hT hm
  obtain ⟨G,iG,hG⟩ := integrable_majorant (scaleSum m) (scaleSum_nonneg m) h₁ h₂
  refine ⟨G,iG,?_⟩
  filter_upwards [hG] with r hr
  intro n i hi
  exact (Finset.single_le_sum (f:=fun i => scaled n i r^(2*m))
    (fun j _ => pow_nonneg (scaled_nonneg n j r) _) (Finset.mem_range.mpr hi)).trans (hr n)

end UV.BandExchange

end

/-! One measurable edge modulus has all finite polynomial moments simultaneously. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge

abbrev EdgeKey := Σ n : ℕ, Fin (2^n)
def anchorKey : EdgeKey := ⟨0,⟨0,by decide⟩⟩

def score {T : ℝ} (i : EdgeKey) (r : RadialHistory T) : ℝ :=
  max 1 (scaled i.1 i.2.val r)

def modulus {T : ℝ} (r : RadialHistory T) : ℝ := ⨆ i,score i r

theorem meas_modulus {T : ℝ} : Measurable (modulus (T:=T)) :=
  Measurable.iSup fun i => measurable_const.max (meas_scaled i.1 i.2.val)

theorem cap_root {T : ℝ} {m : ℕ} (hm : 10≤m) (r : RadialHistory T) (G : ℝ)
    (h : ∀ n i,i<2^n → scaled n i r^(2*m) ≤ G) :
    1≤modulus r ∧ (∀ n i,i<2^n → scaled n i r ≤ modulus r) ∧ modulus r^(2*m) ≤ 1+G := by
  let k := 2*m
  have hk : 0<k := by dsimp [k]; omega
  have kg : 0≤G := (pow_nonneg (scaled_nonneg 0 0 r) _).trans (h 0 0 (by decide))
  let M := (1+G)^((k:ℝ)⁻¹)
  have e : M^k=1+G := by
    unfold M
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have le (i : EdgeKey) : score i r ≤ M := by
    apply le_of_pow_le_pow_left₀ hk.ne' (by unfold M; positivity)
    rw [e]
    unfold score
    rcases le_total 1 (scaled i.1 i.2.val r) with h₁|h₁
    · rw [max_eq_right h₁]
      exact (h i.1 i.2.val i.2.isLt).trans (le_add_of_nonneg_left zero_le_one)
    · rw [max_eq_left h₁,one_pow]; exact le_add_of_nonneg_right kg
  have bd : BddAbove (range fun i => score i r) := ⟨M,forall_mem_range.mpr le⟩
  have one : 1≤modulus r := (le_max_left _ _).trans
    (le_ciSup (f:=fun i => score i r) bd anchorKey)
  haveI : Nonempty EdgeKey := ⟨anchorKey⟩
  refine ⟨one,fun n i hi => (le_max_right _ _).trans (le_ciSup (f:=fun j => score j r) bd ⟨n,i,hi⟩),?_⟩
  exact (pow_le_pow_left₀ (zero_le_one.trans one) (ciSup_le le) k).trans_eq e

theorem modulus_edges {T : ℝ} (hT : 0<T) :
    ∀ᵐ r ∂neutralContinuousRadialLaw hT, 1≤modulus r ∧ ∀ n i, i<2^n →
      |r.val (gridTime T n (i+1))-r.val (gridTime T n i)| ≤ modulus r * mesh^n := by
  obtain ⟨G,_,h⟩ := power_majorant hT (m:=10) le_rfl
  filter_upwards [h] with r hr
  have c := cap_root le_rfl r (G r) hr
  exact ⟨c.1,fun n i hi => (div_le_iff₀ (pow_pos mesh_pos n)).mp (c.2.1 n i hi)⟩

theorem modulus_moment {T : ℝ} (hT : 0<T) (p : ℕ) :
    Integrable (fun r => modulus r^p) (neutralContinuousRadialLaw hT) := by
  letI := neutral_continuous_radial_probability hT
  obtain ⟨G,iG,h⟩ := power_majorant hT (m:=10+p) (by omega)
  apply ((integrable_const (1:ℝ)).add iG).mono' (meas_modulus.pow_const _).aestronglyMeasurable
  filter_upwards [h] with r hr
  have c := cap_root (m:=10+p) (by omega) r (G r) hr
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans c.1) _)]
  exact (pow_le_pow_right₀ c.1 (show p ≤ 2*(10+p) by omega)).trans c.2.2

end UV.BandExchange

end

/-! From the same dyadic grid to all pairs of times on one continuous trajectory. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
open private UV.OpticalPairVolume.nearbyIndex UV.OpticalPairVolume.nearNode
  UV.OpticalPairVolume.near_le UV.OpticalPairVolume.near_tendsto from UV.NeutralTipContinuousPath

def idx (s : unitInterval) (n : ℕ) := UV.OpticalPairVolume.nearbyIndex s n

theorem floor_window (s : unitInterval) (n : ℕ) :
    (idx s n:ℝ) ≤ (2:ℝ)^n*(s:ℝ) ∧ (2:ℝ)^n*(s:ℝ)< (idx s n:ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) s.property.1),Nat.lt_floor_add_one _⟩

theorem child (s : unitInterval) (n : ℕ) :
    idx s (n+1)=2*idx s n ∨ idx s (n+1)=2*idx s n+1 := by
  have h := floor_window s n
  have k := floor_window s (n+1)
  rw [pow_succ] at k
  have u : idx s (n+1)<2*idx s n+2 := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [h.2,k.1]
  have v : 2*idx s n < idx s (n+1)+1 := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [h.1,k.2]
  omega

theorem index_gap (s t : unitInterval) (n : ℕ) (h : (s:ℝ)-(t:ℝ)≤(1/2:ℝ)^n) :
    idx s n ≤ idx t n+1 := by
  have b : idx s n < idx t n+2 := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    rw [div_pow,one_pow,le_div_iff₀ (by positivity)] at h
    linarith only [(floor_window s n).1,(floor_window t n).2,h]
  omega

def edgeControl {T : ℝ} (r : RadialHistory T) : Prop :=
  1≤modulus r ∧ ∀ n i, i<2^n →
    |r.val (gridTime T n (i+1))-r.val (gridTime T n i)| ≤ modulus r * mesh^n

def sample {T : ℝ} (r : RadialHistory T) (s : unitInterval) (n : ℕ) :=
  r.val (gridTime T n (idx s n))

theorem sample_step {T : ℝ} {r : RadialHistory T} (hr : edgeControl r)
    (s : unitInterval) (n : ℕ) :
    dist (sample r s n) (sample r s (n+1)) ≤ modulus r * mesh^(n+1) := by
  have eqn : gridTime T (n+1) (2*idx s n)=gridTime T n (idx s n) := by
    unfold gridTime
    push_cast
    rw [pow_succ]
    ring
  rw [dist_comm,Real.dist_eq]
  unfold sample
  rw [←eqn]
  rcases child s n with e|e
  · rw [e,sub_self,abs_zero]
    exact mul_nonneg (zero_le_one.trans hr.1) (pow_nonneg mesh_pos.le _)
  · have h : idx s (n+1) ≤ 2^(n+1) := UV.OpticalPairVolume.near_le s _
    rw [e]
    exact hr.2 _ _ (by omega)

theorem sample_limit {T : ℝ} (r : RadialHistory T) (s : unitInterval) :
    Tendsto (sample r s) atTop (𝓝 (r.val (T-T*(s:ℝ)))) := by
  have a : Tendsto (fun n => (UV.OpticalPairVolume.nearNode s n:ℝ)) atTop (𝓝 (s:ℝ)) :=
    tendsto_subtype_rng.mp (UV.OpticalPairVolume.near_tendsto s)
  apply (r.val.continuous.tendsto _ |>.comp (tendsto_const_nhds.sub (a.const_mul T))).congr
  intro n
  change r.val (T-T*((idx s n:ℝ)/(2:ℝ)^n))=r.val (gridTime T n (idx s n))
  rw [←mul_div_assoc]
  rfl

theorem sample_error {T : ℝ} {r : RadialHistory T} (hr : edgeControl r)
    (s : unitInterval) (n : ℕ) :
    |sample r s n - r.val (T-T*(s:ℝ))| ≤ 3 * (modulus r * mesh^n) := by
  let f := fun j => sample r s (j+n)
  have lim : Tendsto f atTop (𝓝 (r.val (T-T*(s:ℝ)))) := (tendsto_add_atTop_iff_nat n).mpr (sample_limit r s)
  have step (j : ℕ) : dist (f j) (f (j+1)) ≤ (modulus r * mesh^(n+1))*mesh^j := by
    dsimp [f]
    rw [show j+1+n=j+n+1 by omega,mul_assoc,←pow_add,show n+1+j=j+n+1 by omega]
    exact sample_step hr s _
  have h := dist_le_of_le_geometric_of_tendsto₀ mesh (modulus r * mesh^(n+1)) (by norm_num [mesh]) step lim
  dsimp [f] at h
  rw [zero_add,Real.dist_eq,pow_succ] at h
  exact h.trans_eq (by unfold mesh; ring)

theorem dyadic_close {T : ℝ} {r : RadialHistory T} (hr : edgeControl r)
    (s t : unitInterval) (n : ℕ) (h : |(s:ℝ)-(t:ℝ)| ≤ (1/2:ℝ)^n) :
    |r.val (T-T*(s:ℝ)) - r.val (T-T*(t:ℝ))| ≤ 7 * (modulus r * mesh^n) := by
  have a := index_gap s t n ((abs_le.mp h).2)
  have b := index_gap t s n (by linarith only [(abs_le.mp h).1])
  have step : |sample r s n - sample r t n| ≤ modulus r * mesh^n := by
    unfold sample
    rcases lt_trichotomy (idx s n) (idx t n) with z|z|z
    · have e : idx t n ≤ 2^n := UV.OpticalPairVolume.near_le t n
      rw [abs_sub_comm,show idx t n=idx s n+1 by omega]
      exact hr.2 _ _ (by omega)
    · rw [z,sub_self,abs_zero]
      exact mul_nonneg (zero_le_one.trans hr.1) (pow_nonneg mesh_pos.le _)
    · have e : idx s n ≤ 2^n := UV.OpticalPairVolume.near_le s n
      rw [show idx s n=idx t n+1 by omega]
      exact hr.2 _ _ (by omega)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp step,abs_le.mp (sample_error hr s n),abs_le.mp (sample_error hr t n)]

end UV.BandExchange

end

/-! Uniform physical-time control at the fifth-power window and all finite moments of its random constant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge

theorem mesh_bound {T ρ : ℝ} (hT : 0<T) (hρ : 0<ρ) (n : ℕ)
    (hn : (1/2:ℝ)^(n+1)<ρ^5/T) : mesh^n ≤ (1+2/T)*ρ^2 := by
  have z : (1/2:ℝ)^n ≤ 2/T*ρ^5 := by
    rw [pow_succ,div_eq_mul_inv (ρ^5)] at hn
    rw [div_eq_mul_inv 2 T]
    linarith only [hn]
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
  have h : 2/T≤1+2/T := le_add_of_nonneg_left zero_le_one
  calc
    _ = (mesh^5)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ((1/2:ℝ)^2)^n := pow_le_pow_left₀ (pow_nonneg mesh_pos.le _) (by norm_num [mesh]) _
    _ = ((1/2:ℝ)^n)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (2/T*ρ^5)^2 := pow_le_pow_left₀ (by positivity) z 2
    _ = (2/T)^2*(ρ^2)^5 := by ring
    _ ≤ _ := by
      rw [mul_pow (1+2/T)]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) h _).trans
        (pow_le_pow_right₀ (by linarith [div_pos (by norm_num : (0:ℝ)<2) hT]) (by decide))) (by positivity)

def osc {T : ℝ} (r : RadialHistory T) := 7 * (1+2/T) * modulus r

theorem osc_meas {T : ℝ} : Measurable (osc (T:=T)) := measurable_const.mul meas_modulus

theorem osc_moment {T : ℝ} (hT : 0<T) (p : ℕ) :
    Integrable (fun r => osc r^p) (neutralContinuousRadialLaw hT) := by
  simp_rw [osc,mul_pow]
  exact (modulus_moment hT p).const_mul _

theorem osc_one {T : ℝ} (hT : 0<T) {r : RadialHistory T} (hr : edgeControl r) : 1≤osc r := by
  unfold osc
  exact one_le_mul_of_one_le_of_one_le (by linarith [div_pos (by norm_num : (0:ℝ)<2) hT]) hr.1

def slabCoord {T : ℝ} (hT : 0<T) {s : ℝ} (hs : s∈Icc (0:ℝ) T) : unitInterval :=
  ⟨(T-s)/T, div_nonneg (sub_nonneg.mpr hs.2) hT.le,(div_le_one hT).mpr (sub_le_self _ hs.1)⟩

theorem coord_eq {T : ℝ} (hT : 0<T) {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    T-T*(slabCoord hT hs:ℝ)=s := by
  change T-T*((T-s)/T)=s
  field_simp
  ring

theorem path_window {T : ℝ} (hT : 0<T) {r : RadialHistory T} (hr : edgeControl r)
    {s t ρ : ℝ} (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T)
    (hρ : 0<ρ) (h : |s-t|≤ρ^5) : |r.val s - r.val t| ≤ osc r * ρ^2 := by
  let x := slabCoord hT hs
  let y := slabCoord hT ht
  have hx : |(x:ℝ)-(y:ℝ)| ≤ min (ρ^5/T) 1 := by
    apply le_min
    · change |(T-s)/T-(T-t)/T|≤_
      rw [←sub_div,show T-s-(T-t)=t-s by ring,abs_div,abs_of_pos hT,abs_sub_comm]
      exact div_le_div_of_nonneg_right h hT.le
    · exact abs_le.mpr (by constructor <;> linarith only [x.property.1,x.property.2,y.property.1,y.property.2])
  obtain ⟨n,hn,hmax⟩ := exists_nat_pow_near_of_lt_one
    (show 0<min (ρ^5/T) 1 by positivity) (min_le_right _ _) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have d := dyadic_close hr x y n (hx.trans hmax)
  unfold x y at d
  rw [coord_eq hT hs,coord_eq hT ht] at d
  exact d.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mesh_bound hT hρ n (hn.trans_le (min_le_left _ _))) (zero_le_one.trans hr.1))
    (by norm_num : (0:ℝ)≤7)).trans_eq (by unfold osc; ring))

end UV.BandExchange

end

/-! Uniform positive mass of a tip band with controlled oscillation, for every deterministic start time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
open scoped ENNReal

def band (ρ : ℝ) := Ioc ρ (3*ρ/2)

theorem tip_band :
    ∃ R>0, ∃ c>0, ∀ ρ∈Ioc (0:ℝ) R,
      c*ρ^5 ≤ (quarticRadiusLaw neutralChargeDensity).real (band ρ) := by
  letI := neutral_density_data.1
  have hp : 0<neutralTipValue^2 := sq_pos_of_pos actual_neutral_tip.1
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (neutral_density_data.2.2.2.2.eventually_const_lt (half_lt_self hp))
  change 0<ε at hε
  refine ⟨ε/2,by positivity,neutralTipValue^2/4,by positivity,?_⟩
  intro ρ hρ
  have p := hρ.1
  have e : band ρ ∩ Ioi (0:ℝ)=band ρ :=
    inter_eq_left.mpr fun _ hx => p.trans hx.1
  have b : ENNReal.ofReal (neutralTipValue^2/4*ρ^5) ≤
      quarticRadiusLaw neutralChargeDensity (band ρ) := by
    unfold quarticRadiusLaw
    rw [withDensity_apply _ (show MeasurableSet (band ρ) from measurableSet_Ioc),
      Measure.restrict_restrict (show MeasurableSet (band ρ) from measurableSet_Ioc),e]
    calc
      _ = ∫⁻ _ in band ρ, ENNReal.ofReal (ρ^4*(neutralTipValue^2/2)) := by
        rw [lintegral_const,Measure.restrict_apply_univ,band,Real.volume_Ioc,
          ←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (band ρ) from measurableSet_Ioc)] with r hr
        have d : neutralTipValue^2/2 < neutralChargeDensity r :=
          h (show r∈Ioo 0 ε from ⟨p.trans hr.1,by linarith only [hr.2,hρ.2,p]⟩)
        exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_left₀ p.le hr.1.le _) d.le
          (by positivity) (pow_nonneg (p.trans hr.1).le _))
  exact (ENNReal.toReal_ofReal (by positivity)).symm.le.trans
    (ENNReal.toReal_mono (measure_ne_top _ _) b)

def eventBand {T : ℝ} (s ρ : ℝ) :=
  {r : RadialHistory T | r.val s∈band ρ ∧ osc r ≤ (2*ρ)⁻¹}

theorem meas_band {T : ℝ} (s ρ : ℝ) : MeasurableSet (eventBand (T:=T) s ρ) :=
  ((meas_read s) measurableSet_Ioc).inter (measurableSet_le osc_meas measurable_const)

theorem osc_tail {T : ℝ} (hT : 0<T) {ρ : ℝ} (hρ : 0<ρ) :
    (neutralContinuousRadialLaw hT).real {r | (2*ρ)⁻¹ < osc r} ≤
      ((∫ r,osc r^6 ∂neutralContinuousRadialLaw hT)*2^6)*ρ^6 := by
  let μ := neutralContinuousRadialLaw hT
  letI := neutral_continuous_radial_probability hT
  have h := mul_meas_ge_le_integral_of_nonneg (μ:=μ)
    (.of_forall fun r => (by positivity : 0≤osc r^6)) (osc_moment hT 6) ((2*ρ)⁻¹^6)
  have sub : {r : RadialHistory T | (2*ρ)⁻¹ < osc r} ⊆ {r | (2*ρ)⁻¹^6 ≤ osc r^6} :=
    fun r hr => pow_le_pow_left₀ (by positivity : 0≤(2*ρ)⁻¹) (show (2*ρ)⁻¹ ≤ osc r from le_of_lt hr) 6
  rw [inv_pow] at sub
  refine (measureReal_mono (μ:=μ) sub).trans ?_
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  ring

theorem band_probability {T : ℝ} (hT : 0<T) :
    ∃ R>0, ∃ c>0, ∀ ρ∈Ioc (0:ℝ) R, ∀ s : ℝ,
      c*ρ^5 ≤ (neutralContinuousRadialLaw hT).real (eventBand s ρ) := by
  obtain ⟨R,hR,c,hc,h⟩ := tip_band
  let μ := neutralContinuousRadialLaw hT
  letI := neutral_continuous_radial_probability hT
  let D := (∫ r,osc r^6 ∂μ)*2^6
  have d : 0≤D := mul_nonneg (integral_nonneg fun r => by positivity) (by positivity)
  refine ⟨min R (c/2/(D+1)),by positivity,c/2,by positivity,?_⟩
  intro ρ hρ s
  have p := hρ.1
  have bound : D*ρ≤c/2 := by
    have z := (le_div_iff₀ (by positivity : 0<D+1)).mp (hρ.2.trans (min_le_right _ _))
    linarith
  have l := h ρ ⟨p,hρ.2.trans (min_le_left _ _)⟩
  rw [←neutral_continuous_radial_marginal hT s,map_measureReal_apply (meas_read s)
    (show MeasurableSet (band ρ) from measurableSet_Ioc)] at l
  have sub : (fun r : RadialHistory T => r.val s) ⁻¹' (band ρ) ⊆
      eventBand s ρ ∪ {r | (2*ρ)⁻¹ < osc r} := by
    intro r hr
    rcases le_or_gt (osc r) ((2*ρ)⁻¹) with e|e
    · exact Or.inl ⟨hr,e⟩
    · exact Or.inr e
  have v := l.trans ((measureReal_mono (μ:=μ) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (osc_tail hT p))))
  change c*ρ^5 ≤ μ.real (eventBand s ρ)+D*ρ^6 at v
  change c/2*ρ^5 ≤ μ.real (eventBand s ρ)
  linarith only [v,mul_le_mul_of_nonneg_right bound (pow_nonneg p.le 5)]

theorem band_path {T : ℝ} (hT : 0<T) {r : RadialHistory T} (hr : edgeControl r)
    {s t ρ : ℝ} (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T)
    (hρ : ρ∈Ioc (0:ℝ) (1/2)) (e : r∈eventBand s ρ)
    (h : |s-t| ≤ 6*ρ^8) : r.val t∈Icc (ρ/2) (2*ρ) := by
  have p := hρ.1
  have b : 6*ρ^8≤ρ^5 := by
    have z := pow_le_pow_left₀ p.le hρ.2 3
    nlinarith only [mul_le_mul_of_nonneg_right z (pow_nonneg p.le 5),pow_pos p 5]
  have cost := (path_window hT hr hs ht p (h.trans b)).trans
    (mul_le_mul_of_nonneg_right e.2 (sq_nonneg _))
  rw [show (2*ρ)⁻¹*ρ^2=ρ/2 by field_simp] at cost
  exact ⟨by linarith only [e.1.1,(abs_le.mp cost).2],by linarith only [e.1.2,(abs_le.mp cost).1]⟩

end UV.BandExchange

end

/-! Two exchange histories in position coordinates. Clockwise edge order is distinct from chronological order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

abbrev Gaps := Fin 3 → ℝ
abbrev Origin (T : ℝ) := ℝ × RadialHistory T
abbrev CrossMarks := OrderedHopWinding × Spatial × ExchangeShape
abbrev Cross (T : ℝ) := Origin T × Gaps × CrossMarks

def beginAt (q : Cross T) := q.1.1
def path (q : Cross T) := q.1.2
def gaps (q : Cross T) := q.2.1
def wind (q : Cross T) := q.2.2.1
def base (q : Cross T) := q.2.2.2.1
def shape (q : Cross T) := q.2.2.2.2

def second (q : Cross T) := beginAt q+gaps q 0
def third (q : Cross T) := second q+gaps q 1
def stopAt (q : Cross T) := third q+gaps q 2
def massTime (q : Cross T) := gaps q 0 + 2*gaps q 1 + gaps q 2
def ordered (T : ℝ) := {q : Cross T |
  0<beginAt q ∧ (∀ i,0<gaps q i) ∧ stopAt q<T}

def crossTime (flip : Bool) (q : Cross T) : Fin 4→ℝ :=
  ![beginAt q,if flip then stopAt q else third q,second q,if flip then third q else stopAt q]
def boundedTime (hT : 0<T) (flip : Bool) (q : Cross T) (i : Fin 4) :=
  projIcc 0 T hT.le (crossTime flip q i)
def depth (flip : Bool) (q : Cross T) (i : Fin 4) :=
  (path q).val (crossTime flip q i)

@[fun_prop] theorem beginAt_cont : Continuous (@beginAt T) := continuous_fst.fst
@[fun_prop] theorem path_cont : Continuous (@path T) := continuous_fst.snd
@[fun_prop] theorem gaps_cont : Continuous (@gaps T) := continuous_snd.fst
@[fun_prop] theorem wind_meas : Measurable (@wind T) := measurable_snd.snd.fst
@[fun_prop] theorem base_cont : Continuous (@base T) := continuous_snd.snd.snd.fst
@[fun_prop] theorem shape_cont : Continuous (@shape T) := continuous_snd.snd.snd.snd
@[fun_prop] theorem second_cont : Continuous (@second T) := by unfold second; fun_prop
@[fun_prop] theorem third_cont : Continuous (@third T) := by unfold third; fun_prop
@[fun_prop] theorem stopAt_cont : Continuous (@stopAt T) := by unfold stopAt; fun_prop
@[fun_prop] theorem massTime_cont : Continuous (@massTime T) := by unfold massTime; fun_prop

theorem ordered_meas (T : ℝ) : MeasurableSet (ordered T) := by
  have g : MeasurableSet {q : Cross T | ∀ i,0<gaps q i} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)
  exact (measurableSet_lt measurable_const beginAt_cont.measurable).inter
    (g.inter (measurableSet_lt stopAt_cont.measurable measurable_const))

theorem chronological {q : Cross T} (h : q∈ordered T) :
    beginAt q<second q ∧ second q<third q ∧ third q<stopAt q :=
  ⟨lt_add_of_pos_right _ (h.2.1 0),lt_add_of_pos_right _ (h.2.1 1),lt_add_of_pos_right _ (h.2.1 2)⟩

theorem in_span {q : Cross T} (h : q∈ordered T) (flip : Bool) (i : Fin 4) :
    crossTime flip q i ∈ Icc (beginAt q) (stopAt q) := by
  obtain ⟨a,b,c⟩ := chronological h
  cases flip <;> fin_cases i <;> simp [crossTime] <;> (try constructor) <;> linarith

theorem times_valid {q : Cross T} (h : q∈ordered T) (flip : Bool) (i : Fin 4) :
    crossTime flip q i ∈ Icc (0:ℝ) T :=
  ⟨h.1.le.trans (in_span h flip i).1,(in_span h flip i).2.trans h.2.2.le⟩

@[fun_prop] theorem crossTime_cont (flip : Bool) (i : Fin 4) :
    Continuous (fun q : Cross T => crossTime flip q i) := by
  cases flip <;> fin_cases i <;> simp [crossTime] <;> fun_prop

@[fun_prop] theorem depth_cont (flip : Bool) (i : Fin 4) : Continuous (fun q : Cross T => depth flip q i) :=
  continuous_eval.comp ((continuous_subtype_val.comp path_cont).prodMk (crossTime_cont ..))

theorem time_coe (hT : 0<T) {q : Cross T} (h : q∈ordered T) (flip : Bool) :
    (fun i => (boundedTime hT flip q i:ℝ)) = crossTime flip q := by
  funext i
  unfold boundedTime
  rw [projIcc_of_mem _ (times_valid h flip i)]

end UV.BandExchange

end

/-! Unfold the three independent lifts. A single period translates the fourth end, with the chosen plaquette at winding zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ}

def startPoint (q : Cross T) (i : Fin 4) := base q + exchangeStarts (shape q) i

def step (L : ℝ) (q : Cross T) (i : Fin 4) :=
  exchangeEdges (shape q) i + (if i=3 then orderedHopLattice L (wind q) else 0)

theorem loop_closes (L : ℝ) (q : Cross T) :
    (∑ i,step L q i)=orderedHopLattice L (wind q) := by
  unfold step
  rw [Finset.sum_add_distrib,exchange_closure]
  simp

theorem zero_step (L : ℝ) {q : Cross T} (h : wind q=0) : step L q=exchangeEdges (shape q) := by
  have e : orderedHopLattice L 0=0 := by ext; simp [orderedHopLattice]
  funext i
  simp [step,h,e]

theorem step_scale (L : ℝ) {q : Cross T} (h : wind q=0) {a : ℝ} {y : ExchangeShape}
    (hy : shape q=a • y) : step L q=fun i => a • exchangeEdges y i := by
  rw [zero_step L h,hy]
  funext i
  fin_cases i <;> simp [exchangeEdges,smul_add]

theorem start_scale {q : Cross T} {a : ℝ} {y : ExchangeShape} (hy : shape q=a • y) :
    startPoint q=fun i => base q+a • exchangeStarts y i := by
  funext i
  rw [startPoint,hy]
  fin_cases i <;> simp [exchangeStarts,smul_add]

theorem join_edges (L : ℝ) (q : Cross T) :
    startPoint q 0+step L q 0=startPoint q 1 ∧
    startPoint q 1+step L q 1=startPoint q 2 ∧
    startPoint q 2+step L q 2=startPoint q 3 ∧
    startPoint q 3+step L q 3=base q+orderedHopLattice L (wind q) := by
  simp [startPoint,step,exchangeStarts,exchangeEdges,add_assoc]

@[fun_prop] theorem start_cont (i : Fin 4) : Continuous (fun q : Cross T => startPoint q i) := by
  fin_cases i <;> simp [startPoint,exchangeStarts] <;> fun_prop

@[fun_prop] theorem step_meas (L : ℝ) (i : Fin 4) : Measurable (fun q : Cross T => step L q i) := by
  have m : Measurable (fun q : Cross T => orderedHopLattice L (wind q)) :=
    (measurable_of_countable (orderedHopLattice L)).comp wind_meas
  fin_cases i <;> simp [step,exchangeEdges] <;> fun_prop

def spatial (L κ : ℝ) (flip : Bool) (q : Cross T) :=
  ∏ i,twoBandDisplacementDensity (sqrt (κ*depth flip q i)) (step L q i)
def crossedPhoton (L : ℝ) (flip : Bool) (q : Cross T) :=
  exchangeHalfVariance (2*π/L) (L^3) (startPoint q) (step L q) (depth flip q) (crossTime flip q)
def crossedProbe (hT : 0<T) (L : ℝ) (B : SlabProbe T) (flip : Bool) (q : Cross T) :=
  ∑ i,probeChord L B (boundedTime hT flip q i) (depth flip q i) (startPoint q i) (step L q i)

theorem spatial_nn (L κ : ℝ) (flip : Bool) (q : Cross T) : 0≤spatial L κ flip q := by
  apply Finset.prod_nonneg
  intro i _
  unfold twoBandDisplacementDensity
  positivity

theorem spatial_meas (L κ : ℝ) (flip : Bool) : Measurable (@spatial T L κ flip) := by
  apply Finset.measurable_prod
  intro i _
  unfold twoBandDisplacementDensity
  fun_prop

theorem crossedPhoton_meas (L : ℝ) (flip : Bool) : Measurable (@crossedPhoton T L flip) :=
  meas_maxwell _ _ (x:=startPoint) (z:=step L) (u:=depth flip) (t:=crossTime flip)
    (fun i => (start_cont i).measurable) (step_meas L) (fun i => (depth_cont flip i).measurable)
    (fun i => (crossTime_cont flip i).measurable)

theorem crossedProbe_meas (hT : 0<T) (L : ℝ) (B : SlabProbe T) (flip : Bool) :
    Measurable (crossedProbe hT L B flip) := by
  apply Finset.measurable_sum
  intro i _
  exact (probe_chord_continuous L B).measurable.comp
    ((((continuous_projIcc (h:=hT.le)).measurable.comp (crossTime_cont flip i).measurable).prodMk
      (depth_cont flip i).measurable).prodMk ((start_cont i).measurable.prodMk (step_meas L i)))

end UV.BandExchange

end

/-! The charged clock is one, two, one. After the first crossed annihilation the two remaining sites form a different pair. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped Classical

def stage₁ (q : Cross T) := Ioc (beginAt q) (second q)
def stage₂ (q : Cross T) := Ioc (second q) (third q)
def stage₃ (q : Cross T) := Ioc (third q) (stopAt q)
def occupied (q : Cross T) := Ioc (beginAt q) (stopAt q)

def countCross (q : Cross T) (v : ℝ) : ℝ :=
  if v∈occupied q then (if v∈stage₂ q then 2 else 1) else 0

theorem middle_meas : MeasurableSet {p : Cross T × ℝ | p.2∈stage₂ p.1} :=
  (measurableSet_lt (second_cont.measurable.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (third_cont.measurable.comp measurable_fst))

theorem last_meas : MeasurableSet {p : Cross T × ℝ | p.2∈stage₃ p.1} :=
  (measurableSet_lt (third_cont.measurable.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (stopAt_cont.measurable.comp measurable_fst))

theorem all_meas : MeasurableSet {p : Cross T × ℝ | p.2∈occupied p.1} :=
  (measurableSet_lt (beginAt_cont.measurable.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (stopAt_cont.measurable.comp measurable_fst))

theorem countCross_meas : Measurable (Function.uncurry (@countCross T)) :=
  Measurable.ite all_meas (Measurable.ite middle_meas measurable_const measurable_const) measurable_const

theorem count_cap (q : Cross T) (v : ℝ) : |countCross q v|≤2 := by
  unfold countCross
  split_ifs <;> norm_num

def crossedAng (q : Cross T) :=
  ∫ v in occupied q,countCross q v ^2 * clock (path q) v

theorem crossedAng_eq {q : Cross T} (hq : q∈ordered T) :
    crossedAng q=ang (path q) (countCross q) := by
  have sub : occupied q ⊆ Ioc 0 T := fun _ h => ⟨hq.1.trans h.1,h.2.trans hq.2.2.le⟩
  let f := fun v => countCross q v ^2 * clock (path q) v
  have e : (occupied q).indicator f = f := by
    ext v
    by_cases h : v∈occupied q
    · simp [h]
    · simp [h,f,countCross]
  have m : MeasurableSet (occupied q) := measurableSet_Ioc
  change (∫ v in occupied q,f v)=∫ v,f v ∂slab T
  conv_rhs => rw [←e,integral_indicator m,slab,Measure.restrict_restrict m,inter_eq_left.mpr sub]

theorem crossedAng_meas : Measurable (@crossedAng T) := by
  have ev : Continuous (fun q : Cross T × ℝ => (path q.1).val q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (path_cont.comp continuous_fst)).prodMk continuous_snd)
  have a := ((countCross_meas (T:=T)).pow_const (2:ℕ)).mul (ev.measurable.inv.pow_const (8:ℕ))
  have m := (a.indicator all_meas).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ))
  convert m.measurable using 1
  funext q
  exact (integral_indicator (μ:=volume) (s:=occupied q)
    (f:=fun v => countCross q v ^2 * clock (path q) v) measurableSet_Ioc).symm

def residStart (flip : Bool) (q : Cross T) :=
  if flip then startPoint q 2 else startPoint q 0
def residStep (flip : Bool) (q : Cross T) :=
  if flip then startPoint q 1-startPoint q 2 else startPoint q 3-startPoint q 0

def crossX (flip : Bool) (q : Cross T) (v : ℝ) : Fin 2→Spatial :=
  ![if v∈stage₃ q then residStart flip q else startPoint q 0,startPoint q 2]

def crossZ (L : ℝ) (flip : Bool) (q : Cross T) (v : ℝ) : Fin 2→Spatial :=
  ![if v∈occupied q then (if v∈stage₃ q then residStep flip q else step L q 0) else 0,
    if v∈stage₂ q then step L q 2 else 0]

theorem crossX_meas (flip : Bool) (i : Fin 2) :
    Measurable (fun p : Cross T × ℝ => crossX flip p.1 p.2 i) := by
  have m : Measurable (@residStart T flip) := by unfold residStart; cases flip <;> simp <;> fun_prop
  fin_cases i
  · exact Measurable.ite last_meas (m.comp measurable_fst)
      ((start_cont 0).measurable.comp measurable_fst)
  · exact (start_cont 2).measurable.comp measurable_fst

theorem crossZ_meas (L : ℝ) (flip : Bool) (i : Fin 2) :
    Measurable (fun p : Cross T × ℝ => crossZ L flip p.1 p.2 i) := by
  have m : Measurable (@residStep T flip) := by unfold residStep; cases flip <;> simp <;> fun_prop
  fin_cases i
  · exact Measurable.ite all_meas (Measurable.ite last_meas (m.comp measurable_fst)
      ((step_meas L 0).comp measurable_fst)) measurable_const
  · exact Measurable.ite middle_meas ((step_meas L 2).comp measurable_fst) measurable_const

def crossedGauss (L : ℝ) (flip : Bool) (q : Cross T) :=
  gaussAction (2*π/L) (L^3) (path q) (crossX flip q) (crossZ L flip q)

theorem crossedGauss_meas (L : ℝ) (flip : Bool) : Measurable (@crossedGauss T L flip) :=
  meas_gaussAction _ _ (x:=crossX flip) (z:=crossZ L flip) path_cont.measurable
    (crossX_meas flip) (crossZ_meas L flip)

end UV.BandExchange

end

/-! Positive magnitudes for the two crossed Wick contractions, before the common determinant sign and factorial. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

attribute [local instance] Real.fact_zero_lt_one

def crossedCost (L : ℝ) (flip : Bool) (q : Cross T) :=
  crossedPhoton L flip q+crossedGauss L flip q

def crossedWeight (L κ m : ℝ) (ℓ : ℤ) (flip : Bool) (q : Cross T) :=
  exp (-(2*m*massTime q))*exp (-((ℓ:ℝ)^2*crossedAng q))*spatial L κ flip q

def crossedTerm (hT : 0<T) (L κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T)
    (flip : Bool) (n j : ℕ) (q : Cross T) :=
  crossedWeight L κ m ℓ flip q * crossedCost L flip q^n * crossedProbe hT L B flip q^j

theorem crossedCost_nn {L : ℝ} (hL : 0<L) (flip : Bool) (q : Cross T) : 0≤crossedCost L flip q :=
  add_nonneg (maxwell_nn (pow_pos hL 3) ..) (gaussAction_nn _ (pow_pos hL 3) ..)

theorem crossedWeight_nn (L κ m : ℝ) (ℓ : ℤ) (flip : Bool) (q : Cross T) :
    0≤crossedWeight L κ m ℓ flip q :=
  mul_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _)) (spatial_nn ..)

theorem crossedTerm_nn (hT : 0<T) {L : ℝ} (hL : 0<L) (κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T)
    (flip : Bool) (n j : ℕ) (hj : Even j) (q : Cross T) :
    0≤crossedTerm hT L κ m ℓ B flip n j q :=
  mul_nonneg (mul_nonneg (crossedWeight_nn ..) (pow_nonneg (crossedCost_nn hL ..) _)) (hj.pow_nonneg _)

theorem crossedCost_meas (L : ℝ) (flip : Bool) : Measurable (@crossedCost T L flip) :=
  (crossedPhoton_meas L flip).add (crossedGauss_meas L flip)

theorem crossedWeight_meas (L κ m : ℝ) (ℓ : ℤ) (flip : Bool) :
    Measurable (@crossedWeight T L κ m ℓ flip) := by
  unfold crossedWeight
  exact (((measurable_const.mul massTime_cont.measurable).neg.exp).mul
    (measurable_const.mul crossedAng_meas).neg.exp).mul (spatial_meas L κ flip)

theorem crossedTerm_meas (hT : 0<T) (L κ m : ℝ) (ℓ : ℤ) (B : SlabProbe T) (flip : Bool) (n j : ℕ) :
    Measurable (crossedTerm hT L κ m ℓ B flip n j) :=
  ((crossedWeight_meas L κ m ℓ flip).mul ((crossedCost_meas L flip).pow_const n)).mul
    ((crossedProbe_meas hT L B flip).pow_const j)

theorem mass_cap {q : Cross T} (hq : q∈ordered T) (hm : 0<m) :
    exp (-(4*m*T)) ≤ exp (-(2*m*massTime q)) := by
  have h : massTime q ≤ 2*T := by
    have e := hq.2.2
    unfold massTime
    unfold stopAt third second at e
    linarith only [e,hq.1,hq.2.1 0,hq.2.1 2]
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hm.le]

theorem crossed_clock_floor {q : Cross T} (hq : q∈ordered T) {ρ : ℝ} (p : 0<ρ)
    (short : stopAt q-beginAt q≤6*ρ^8) (ℓ : ℤ)
    (ok : ∀ v∈Icc (beginAt q) (stopAt q),(path q).val v∈Icc (ρ/2) (2*ρ)) :
    exp (-6144*(ℓ:ℝ)^2) ≤ exp (-((ℓ:ℝ)^2 * crossedAng q)) := by
  obtain ⟨a,b,c⟩ := chronological hq
  have sl := a.trans (b.trans c)
  have m : Measurable (countCross q) := countCross_meas.comp (measurable_prodMk_left (x:=q))
  rw [←neg_mul]
  apply exchange_angular_lower ℓ p sl.le short (path q).val (countCross q)
    (path q).val.continuous.measurable m
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ⟨(ok t (Ioc_subset_Icc_self ht)).1,count_cap q t⟩

end UV.BandExchange

end

/-! Combine the transverse oscillator spectrum with the instantaneous two-pair charge spectrum. Both squares are formed before integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open ProbabilityTheory
variable {V L : ℝ}

def transverse (d : ℝ) (x z : Fin 4→Spatial) (u t : Fin 4→ℝ) (a : Mode) :=
  exchangeFrequency d x z u t a.1 a.2

def gaussTerm (d V : ℝ) (p : RadialHistory T) (x z : ℝ → Fin 2→Spatial) (k : OrderedHopWinding) :=
  (∫ ν,exchangeGaussSpectrum (fun _=>d) 0 T (fun v => |p.val v|)
    (fun i v => x v i) (fun i v => z v i) k ν)/(2*π)/V

def fieldFactor (P G e : ℝ) : ℂ :=
  charFun (gaussianReal 0 (2*P).toNNReal) e * charFun (gaussianReal 0 (2*G).toNNReal) e

theorem scalar_gaussian {Y : ℝ} (p : 0≤Y) (e : ℝ) :
    charFun (gaussianReal 0 (2*Y).toNNReal) e = (exp (-(e^2*Y)):ℂ) := by
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  ring

theorem gaussian_product {P G : ℝ} (p : 0≤P) (g : 0≤G) (e : ℝ) :
    fieldFactor P G e = (exp (-(e^2*(P+G))):ℂ) := by
  rw [fieldFactor,scalar_gaussian p,scalar_gaussian g,←Complex.ofReal_mul,←exp_add,
    mul_add,neg_add]

theorem cross_spectrum (hT : 0<T) (hL : 0<L) (f : Bool) {q : Cross T} (hq : q∈ordered T) :
    let δ := 2*π/L
    let X := crossX f q
    let Z := crossZ L f q
    let F := transverse δ (startPoint q) (step L q) (depth f q) (crossTime f q)
    Integrable F spectralMeasure ∧
    (∫ a,F a ∂spectralMeasure)/(2*L^3)=crossedPhoton L f q ∧
    HasSum (gaussTerm δ (L^3) (path q) X Z) (crossedGauss L f q) ∧
    ∀ e,fieldFactor (crossedPhoton L f q) (crossedGauss L f q) e =
      (exp (-(e^2*crossedCost L f q)):ℂ) := by
  intro δ X Z F
  have hd : 0<δ := by dsimp [δ]; positivity
  have hv := pow_pos hL 3
  have u (i : Fin 4) : 0<depth f q i := (path q).property _ (times_valid hq f i)
  let b := Finset.univ.inf' Finset.univ_nonempty (depth f q)
  have hb : 0<b := (Finset.lt_inf'_iff ..).mpr fun i _ => u i
  obtain ⟨i,_,e⟩ := exchange_frequency_mass hd hb (startPoint q) (step L q)
    (depth f q) (crossTime f q) (fun j => Finset.inf'_le _ (Finset.mem_univ j))
  have g := gauss_sewing hT hd hv (path q) X Z
    (fun a => (crossX_meas f a).comp (measurable_prodMk_left (x:=q)))
    (fun a => (crossZ_meas L f a).comp (measurable_prodMk_left (x:=q)))
  exact ⟨i,congrArg (fun a => a/(2*L^3)) e,g.2,
    gaussian_product (maxwell_nn hv ..) (gaussAction_nn _ hv ..)⟩

theorem pair_spectrum (hT : 0<T) (hd : 0<d) {q : Twin T} (hq : valid q) :
    let V := (2*π/d)^3
    Integrable (directSpec d q) spectralMeasure ∧
    (∫ a,directSpec d q a ∂spectralMeasure)/(2*V)=pairPhoton d q ∧
    HasSum (gaussTerm d V q.1.2 (pairStart q) (pairStep q)) (bothGauss d q) ∧
    ∀ e,fieldFactor (pairPhoton d q) (bothGauss d q) e =
      (exp (-(e^2*twinCost d q)):ℂ) := by
  intro V
  have hv : 0<V := by dsimp [V]; positivity
  have mx : ∀ i, Measurable fun v => pairStart q v i := fun _=>measurable_const
  have mz : ∀ i, Measurable fun v => pairStep q v i := by
    intro i
    fin_cases i
    · exact active_meas.comp (measurable_prodMk_left (x:=left q))
    · exact active_meas.comp (measurable_prodMk_left (x:=right q))
  obtain ⟨i,c,_⟩ := pair_photon_bound hd q hq
  exact ⟨i,c,(gauss_sewing hT hd hv _ _ _ mx mz).2,
    gaussian_product (maxwell_nn hv ..) (gaussAction_nn _ hv ..)⟩

end UV.BandExchange

end

/-! Vacuum words, their two independent fermion signs and the labels of the remaining charged sites. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

attribute [local instance] Real.fact_zero_lt_one

def deltaN (b : Bool) : ℤ := if b then 1 else -1

def balanced (w : Fin 4→Bool) : Prop :=
  0≤deltaN (w 0) ∧ 0≤deltaN (w 0)+deltaN (w 1) ∧
  0≤deltaN (w 0)+deltaN (w 1)+deltaN (w 2) ∧
  deltaN (w 0)+deltaN (w 1)+deltaN (w 2)+deltaN (w 3)=0

theorem vacuum_words : ∀ w : Fin 4→Bool,balanced w ↔
    w=![true,false,true,false] ∨ w=![true,true,false,false] := by
  intro w
  have e : w=![w 0,w 1,w 2,w 3] := by funext i;fin_cases i <;> rfl
  rw [e]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> simp [balanced,deltaN]

def permutationWeight {K : Type*} [CommRing K] (P : Matrix (Fin 2) (Fin 2) K) (b : Bool) :=
  if b then P 0 1*P 1 0 else P 0 0*P 1 1

def sign {K : Type*} [CommRing K] (a b : Bool) : K := if a=b then 1 else -1

theorem signed_pairings {K : Type*} [CommRing K] (P H : Matrix (Fin 2) (Fin 2) K) :
    P.det*H.det = ∑ a : Bool,∑ b : Bool,
      sign a b * permutationWeight P a * permutationWeight H b := by
  rw [exchange_fermion_pairings]
  simp only [Fintype.sum_bool]
  simp [sign,permutationWeight]
  ring

def source (q : Cross T) (b : Bool) := if b then startPoint q 2 else startPoint q 0
def target (q : Cross T) (b : Bool) := if b then startPoint q 3 else startPoint q 1
def firstExit (flip : Bool) : Fin 4 := if flip then 3 else 1
def finalExit (flip : Bool) : Fin 4 := if flip then 1 else 3
def exitCarry (L : ℝ) (q : Cross T) (b : Bool) :=
  if b then orderedHopLattice L (wind q) else 0

theorem crossed_sites (L : ℝ) (q : Cross T) (f : Bool) :
    crossTime f q (firstExit f)=third q ∧ crossTime f q (finalExit f)=stopAt q ∧
    startPoint q (firstExit f)=target q f ∧
    startPoint q (firstExit f)+step L q (firstExit f)=source q (!f)+exitCarry L q f ∧
    residStart f q=source q f ∧ residStart f q+residStep f q=target q (!f) ∧
    startPoint q (finalExit f)=target q (!f) ∧
    startPoint q (finalExit f)+step L q (finalExit f)=source q f+exitCarry L q (!f) ∧
    (sign f (!f):ℤ) = -1 := by
  obtain ⟨_,u,_,v⟩ := join_edges L q
  have h : base q = startPoint q 0 := by simp [startPoint,exchangeStarts]
  rw [h] at v
  cases f <;> simp [crossTime,firstExit,finalExit,source,target,exitCarry,
    residStart,residStep,sign,u,v]

theorem circle_shifts (ℓ : ℤ) (θ : UnitAddCircle) :
    fourier ℓ θ * fourier 0 θ=fourier ℓ θ ∧
    fourier ℓ θ * fourier ℓ θ=fourier (ℓ+ℓ) θ ∧
    star (fourier ℓ θ) * fourier (ℓ+ℓ) θ=fourier ℓ θ ∧
    star (fourier ℓ θ) * fourier ℓ θ=fourier 0 θ := by
  refine ⟨(switched_character ℓ θ).1,fourier_add.symm,?_,(switched_character ℓ θ).2⟩
  rw [fourier_add,←mul_assoc,(switched_character ℓ θ).2,fourier_zero,one_mul]

end UV.BandExchange

end

/-! The direct chart uses creation order to label the two pairs. It contains the alternating word and both equal permutations exactly once. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def apart (T : ℝ) := {q : Twin T | timeOrder q 1 < timeOrder q 2}
def same (T : ℝ) := {q : Twin T | timeOrder q 0 < timeOrder q 2 ∧
  timeOrder q 2 < timeOrder q 1 ∧ timeOrder q 1 < timeOrder q 3}
def nested (T : ℝ) := {q : Twin T | timeOrder q 0 < timeOrder q 2 ∧ timeOrder q 3 < timeOrder q 1}
def orders (T : ℝ) := apart T ∪ same T ∪ nested T
theorem time_meas (i : Fin 4) : Measurable (fun q : Twin T => timeOrder q i) := by
  fin_cases i <;> simp [timeOrder] <;> fun_prop

theorem same_meas (T : ℝ) : MeasurableSet (same T) :=
  (measurableSet_lt (time_meas 0) (time_meas 2)).inter
    ((measurableSet_lt (time_meas 2) (time_meas 1)).inter (measurableSet_lt (time_meas 1) (time_meas 3)))
theorem nested_meas (T : ℝ) : MeasurableSet (nested T) :=
  (measurableSet_lt (time_meas 0) (time_meas 2)).inter (measurableSet_lt (time_meas 3) (time_meas 1))

theorem direct_labels (q : Twin T) (validq : valid q) :
    q∈orders T ↔ timeOrder q 0 < timeOrder q 2 ∧
      timeOrder q 1 ≠ timeOrder q 2 ∧ timeOrder q 1 ≠ timeOrder q 3 := by
  have h : timeOrder q 0 < timeOrder q 1 := validq.1.2.1
  have k : timeOrder q 2 < timeOrder q 3 := validq.2.2.1
  simp only [orders,mem_union,apart,same,nested,mem_setOf_eq]
  constructor
  · rintro ((a|⟨b,c,e⟩)|⟨b,c⟩)
    · exact ⟨h.trans a,a.ne,(a.trans k).ne⟩
    · exact ⟨b,c.ne',e.ne⟩
    · exact ⟨b,(k.trans c).ne',c.ne'⟩
  · rintro ⟨a,b,c⟩
    rcases b.lt_or_gt with d|d
    · exact Or.inl (Or.inl d)
    rcases c.lt_or_gt with f|f
    · exact Or.inl (Or.inr ⟨a,d,f⟩)
    · exact Or.inr ⟨a,f⟩

theorem disjoint_orders (hT : 0<T) (d : ℝ) {F : Twin T → ℂ} (hi : Integrable F (twinLaw hT d)) :
    (∫ q in orders T,F q ∂twinLaw hT d)=
      (∫ q in apart T,F q ∂twinLaw hT d)+(∫ q in same T,F q ∂twinLaw hT d)+
      (∫ q in nested T,F q ∂twinLaw hT d) := by
  have dis : Disjoint (apart T) (same T) :=
    Set.disjoint_left.mpr fun _ a b => (not_lt_of_ge b.2.1.le) a
  have nd : AEDisjoint (twinLaw hT d) (apart T ∪ same T) (nested T) := by
    refine measure_mono_null ?_ (ae_iff.mp (twin_valid hT d))
    rintro q ⟨a,b⟩ h
    have u : timeOrder q 2 < timeOrder q 3 := h.2.2.1
    rcases a with a|a
    · exact (not_lt_of_ge (u.trans b.2).le) a
    · exact (not_lt_of_ge b.2.le) a.2.2
  rw [orders,integral_union_ae nd (nested_meas T).nullMeasurableSet hi.integrableOn hi.integrableOn,
    setIntegral_union dis (same_meas T) hi.integrableOn hi.integrableOn]

theorem direct_sites (d : ℝ) (q : Twin T) :
    starts q 0+lifts d q 0=starts q 1 ∧
    starts q 1+lifts d q 1=starts q 0+orderedHopLattice (2*π/d) (left q).2.1 ∧
    starts q 2+lifts d q 2=starts q 3 ∧
    starts q 3+lifts d q 3=starts q 2+orderedHopLattice (2*π/d) (right q).2.1 := by
  simp [starts,lifts,lastLift,add_assoc]

end UV.BandExchange

end

/-! One-sided charge differences for a single signed sector. The finite step bound uses only the zero-order mass. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def fd (h : ℝ) (F : ℝ→ℝ) : ℕ→ℝ→ℝ
  | 0 => F
  | n+1 => fun x => (fd h F n x - fd h F n (x+h))/h

def cap (h y : ℝ) := (1-exp (-(h*y)))/h

def lap (μ : Measure Ω) (w c : Ω→ℝ) (x : ℝ) :=
  ∫ q,w q * exp (-(x*c q)) ∂μ

def tested (w c : Ω→ℝ) (h : ℝ) (n : ℕ) (x : ℝ) (q : Ω) :=
  w q * exp (-(x*c q)) * cap h (c q)^n

theorem cap_bounds {h y : ℝ} (p : 0<h) (q : 0≤y) :
    0≤cap h y ∧ cap h y ≤ 1/h ∧ cap h y ≤ y := by
  have e := Real.exp_pos (-(h*y))
  have u := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.le q))
  unfold cap
  exact ⟨div_nonneg (by linarith) p.le,div_le_div_of_nonneg_right (by linarith) p.le,
    (div_le_iff₀ p).mpr (by linarith [Real.add_one_le_exp (-(h*y))])⟩

theorem cap_limit (y : ℝ) : Tendsto (fun h=>cap h y) (𝓝[>] 0) (𝓝 y) := by
  have d : HasDerivAt (fun h:ℝ => 1-exp (-(h*y))) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const y).neg.exp.const_sub (1:ℝ))
  have t := d.tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  simpa [cap,div_eq_mul_inv,mul_comm,smul_eq_mul] using t

variable {w c : Ω→ℝ}

theorem tested_int (iw : Integrable w μ) (mc : Measurable c) (pc : ∀ q,0≤c q)
    {h x : ℝ} (ph : 0<h) (px : 0≤x) (n : ℕ) : Integrable (tested w c h n x) μ := by
  apply (iw.norm.mul_const ((1/h)^n)).mono'
  · have me : Measurable (fun q => exp (-(x*c q))*cap h (c q)^n) := by
      unfold cap
      fun_prop
    simpa only [tested,mul_assoc] using iw.aestronglyMeasurable.mul me.aestronglyMeasurable
  apply ae_of_all
  intro q
  have a := cap_bounds ph (pc q)
  have b := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg px (pc q)))
  unfold tested
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (pow_nonneg a.1 _)]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) b)
    (pow_le_pow_left₀ a.1 a.2.1 _) (pow_nonneg a.1 _) (norm_nonneg _)

theorem fd_lap (iw : Integrable w μ) (mc : Measurable c) (pc : ∀ q,0≤c q)
    {h : ℝ} (ph : 0<h) (n : ℕ) {x : ℝ} (px : 0≤x) :
    fd h (lap μ w c) n x = ∫ q,tested w c h n x q ∂μ := by
  induction n generalizing x with
  | zero => simp [fd,lap,tested]
  | succ n ih =>
    rw [fd,ih px,ih (add_nonneg px ph.le),←integral_sub (tested_int iw mc pc ph px n)
      (tested_int iw mc pc ph (add_nonneg px ph.le) n),←integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    unfold tested cap
    rw [add_mul,neg_add,Real.exp_add,pow_succ]
    ring

theorem fd_zero (iw : Integrable w μ) (mc : Measurable c) (pc : ∀ q,0≤c q)
    {h : ℝ} (ph : 0<h) (n : ℕ) :
    fd h (lap μ w c) n 0 = ∫ q,w q * cap h (c q)^n ∂μ := by
  simpa [tested] using fd_lap iw mc pc ph n (le_refl 0)

end UV.BandExchange

end

/-! A positive-sector lower bound implies divergence of the exact forward differences even if a lower derivative does not exist. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w c : Ω→ℝ}

theorem capped_int (iw : Integrable w μ) (mc : Measurable c) (pc : ∀ q,0≤c q)
    {h : ℝ} (ph : 0<h) (n : ℕ) :
    Integrable (fun q => w q * cap h (c q)^n) μ := by
  simpa [tested] using tested_int iw mc pc ph (le_refl 0) n

theorem fd_finite (iw : Integrable w μ) (mc : Measurable c) (pc : ∀ q,0≤c q)
    (n : ℕ) (i : Integrable (fun q=>w q*c q^n) μ) :
    Tendsto (fun h => fd h (lap μ w c) n 0) (𝓝[>] 0) (𝓝 (∫ q,w q*c q^n ∂μ)) := by
  have step : ∀ᶠ h : ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have main : Tendsto (fun h => ∫ q,w q * cap h (c q)^n ∂μ) (𝓝[>] 0)
      (𝓝 (∫ q,w q*c q^n ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun q => ‖w q*c q^n‖)
    · exact step.mono fun _ ph => (capped_int iw mc pc ph n).aestronglyMeasurable
    · filter_upwards [step] with h ph
      apply ae_of_all
      intro q
      have a := cap_bounds ph (pc q)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg a.1 n),
        Real.norm_of_nonneg (pow_nonneg (pc q) n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.1 a.2.2 n) (norm_nonneg _)
    · exact i.norm
    · exact ae_of_all _ fun q => ((cap_limit (c q)).pow n).const_mul _
  exact main.congr' (step.mono fun _ ph => (fd_zero iw mc pc ph n).symm)

theorem fd_infinite (iw : Integrable w μ) (pw : ∀ q,0≤w q)
    (mc : Measurable c) (pc : ∀ q,0≤c q)
    (n : ℕ) (inf : (∫⁻ q, ENNReal.ofReal (w q*c q^n) ∂μ)=⊤) :
    Tendsto (fun h => fd h (lap μ w c) n 0) (𝓝[>] 0) atTop := by
  apply tendsto_iff_seq_tendsto.mpr
  intro h th
  let F (k : ℕ) (q : Ω) := ENNReal.ofReal (w q * cap (h k) (c q)^n)
  have m (k) : AEMeasurable (F k) μ := by
    have p : Measurable (fun q=>cap (h k) (c q)^n) := by unfold cap; fun_prop
    exact (iw.aemeasurable.mul p.aemeasurable).ennreal_ofReal
  have e (q) : liminf (fun k => F k q) atTop = ENNReal.ofReal (w q*c q^n) :=
    (ENNReal.tendsto_ofReal ((((cap_limit (c q)).comp th).pow n).const_mul (w q))).liminf_eq
  have hF := lintegral_liminf_le' m
  simp_rw [e,inf] at hF
  have t : Tendsto (fun k=>∫⁻ q,F k q ∂μ) atTop (𝓝 ⊤) := by
    apply ENNReal.tendsto_nhds_top
    intro b
    exact eventually_lt_of_lt_liminf ((ENNReal.natCast_lt_top b).trans_le hF)
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  apply t.congr'
  filter_upwards [th.eventually self_mem_nhdsWithin] with k hk
  change 0<h k at hk
  change _ = ENNReal.ofReal (fd (h k) (lap μ w c) n 0)
  rw [fd_zero iw mc pc hk,ofReal_integral_eq_lintegral_ofReal (capped_int iw mc pc hk n)]
  · rfl
  · exact ae_of_all _ fun q=>mul_nonneg (pw q) (pow_nonneg (cap_bounds hk (pc q)).1 _)

theorem fd_sub (h : ℝ) (F G : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    fd h (fun a => F a - G a) n x=fd h F n x-fd h G n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [fd,ih];ring

theorem fd_sum (h : ℝ) (F G : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    fd h (fun a => F a + G a) n x=fd h F n x+fd h G n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [fd,ih];ring

theorem fd_scale (h b : ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    fd h (fun a => b*F a) n x=b*fd h F n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [fd,ih];ring

end UV.BandExchange

end

/-! A signed sum will be taken after integrating the five positive chart laws. Keep the source separately from the electromagnetic cost. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

structure ChartLaw (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  w : Ω → ℝ
  y : Ω → ℝ
  l : Ω → ℝ
  mw : Measurable w
  my : Measurable y
  ml : Measurable l
  pw : ∀ q,0≤w q
  py : ∀ q,0≤y q

variable {Ω : Type} [MeasurableSpace Ω] (P : ChartLaw Ω)

def marksAt (j : ℕ) (q : Ω) := P.w q * P.l q ^ j
def bare (n j : ℕ) (q : Ω) := marksAt P j q * P.y q^n
def full : Prop := ∀ n j,Integrable (bare P n j) P.μ
def light : Prop := ∀ j,Integrable (marksAt P j) P.μ

theorem mark_meas (j : ℕ) : Measurable (marksAt P j) := P.mw.mul (P.ml.pow_const j)
theorem mark_nn {j : ℕ} (hj : Even j) (q : Ω) : 0≤marksAt P j q :=
  mul_nonneg (P.pw q) (hj.pow_nonneg _)
theorem full_light (h : full P) : light P := fun j => by simpa [bare] using h 0 j

def realJet (j : ℕ) := lap P.μ (marksAt P j) P.y
def mass (n j : ℕ) := ∫ q,bare P n j q ∂P.μ
def absMass (n j : ℕ) := ∫⁻ q,ENNReal.ofReal (bare P n j q) ∂P.μ

theorem regular (h : full P) (n j : ℕ) :
    Tendsto (fun a => fd a (realJet P j) n 0) (𝓝[>] 0) (𝓝 (mass P n j)) :=
  fd_finite (full_light P h j) P.my P.py n (h n j)

theorem divergent (h : light P) (n : ℕ) {j : ℕ} (hj : Even j) (inf : absMass P n j=⊤) :
    Tendsto (fun a => fd a (realJet P j) n 0) (𝓝[>] 0) atTop :=
  fd_infinite (h j) (mark_nn P hj) P.my P.py n inf

def independent : ChartLaw (Ω×Ω) where
  μ := P.μ.prod P.μ
  w q := P.w q.1*P.w q.2
  y q := P.y q.1+P.y q.2
  l q := P.l q.1+P.l q.2
  mw := (P.mw.comp measurable_fst).mul (P.mw.comp measurable_snd)
  my := (P.my.comp measurable_fst).add (P.my.comp measurable_snd)
  ml := (P.ml.comp measurable_fst).add (P.ml.comp measurable_snd)
  pw _ := mul_nonneg (P.pw _) (P.pw _)
  py _ := add_nonneg (P.py _) (P.py _)

def splitMark (n j r s : ℕ) (z : Ω×Ω) :=
  (bare P r s z.1 * bare P (n-r) (j-s) z.2) * ((n.choose r : ℝ)*(j.choose s:ℝ))

theorem split_product (n j : ℕ) (z : Ω×Ω) :
    bare (independent P) n j z =
      ∑ r ∈ Finset.range (n+1),∑ s ∈ Finset.range (j+1),splitMark P n j r s z := by
  change (P.w z.1*P.w z.2)*(P.l z.1+P.l z.2)^j*(P.y z.1+P.y z.2)^n=_
  rw [add_pow,add_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold splitMark bare marksAt
  ring

theorem independent_full [SFinite P.μ] (hp : full P) : full (independent P) := by
  intro n j
  simp_rw [show bare (independent P) n j = fun z =>
    ∑ r ∈ Finset.range (n+1),∑ s ∈ Finset.range (j+1),splitMark P n j r s z from
    funext (split_product P n j)]
  exact integrable_finset_sum _ fun r _ => integrable_finset_sum _ fun s _ =>
    ((hp r s).mul_prod (hp (n-r) (j-s))).mul_const _

end UV.BandExchange

end

/-! Differentiate the sourced Wilson characteristic only in the smooth background. The electric parameter remains fixed and real. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] (P : ChartLaw Ω)

def entry (j : ℕ) (e b : ℝ) (q : Ω) : ℂ :=
  (marksAt P j q:ℂ) * (exp (-(e^2*P.y q)):ℂ) * Complex.exp (↑(e*(b*P.l q))*Complex.I)

def sourced (j : ℕ) (e b : ℝ) : ℂ := ∫ q,entry P j e b q ∂P.μ

theorem entry_meas (j : ℕ) (e b : ℝ) : Measurable (entry P j e b) := by
  have mw := mark_meas P j
  have my := P.my
  have ml := P.ml
  unfold entry
  fun_prop

theorem entry_norm (j : ℕ) (e b : ℝ) (q : Ω) :
    ‖entry P j e b q‖ ≤ ‖marksAt P j q‖ := by
  rw [entry,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (sq_nonneg _) (P.py q))))

theorem entry_int (h : light P) (j : ℕ) (e b : ℝ) : Integrable (entry P j e b) P.μ :=
  (h j).norm.mono' (entry_meas P j e b).aestronglyMeasurable (.of_forall (entry_norm P j e b))

theorem insertion (h : light P) (j : ℕ) (e b : ℝ) :
    HasDerivAt (sourced P j e) (Complex.I*e*sourced P (j+1) e b) b := by
  let F := entry P j e
  let G (x : ℝ) (q : Ω) := Complex.I*e*entry P (j+1) e x q
  let U (q : Ω) := ‖Complex.I*e‖*‖marksAt P (j+1) q‖
  have i : Integrable U P.μ := (h (j+1)).norm.const_mul _
  have bounds : ∀ᵐ q ∂P.μ,∀ x∈Metric.ball b 1,‖G x q‖≤U q := by
    apply ae_of_all
    intro q x _
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (entry_norm P (j+1) e x q) (norm_nonneg _)
  have dg : ∀ᵐ q ∂P.μ,∀ x∈Metric.ball b 1,HasDerivAt (fun x=>F x q) (G x q) x := by
    apply ae_of_all
    intro q x _
    have dh := ((hasDerivAt_id' x).mul_const (P.l q)).const_mul e
    unfold F G entry marksAt
    convert ((dh.ofReal_comp.mul_const Complex.I).cexp.const_mul _) using 1
    push_cast
    rw [pow_succ]
    ring
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    (bound:=U) (by norm_num : (0:ℝ)<1) (.of_forall fun _=>
      (entry_meas P j e _).aestronglyMeasurable)
    (entry_int P h j e b) ((entry_meas P (j+1) e b).const_mul (Complex.I*e)).aestronglyMeasurable
    bounds i dg).2
  unfold G at main
  rw [integral_const_mul] at main
  exact main

theorem at_zero (j : ℕ) (e : ℝ) :
    sourced P j e 0 = (realJet P j (e^2):ℂ) := by
  unfold sourced realJet lap
  rw [←integral_complex_ofReal]
  simp [entry]

theorem independent_square [SFinite P.μ] (e b : ℝ) :
    sourced (independent P) 0 e b = sourced P 0 e b ^ 2 := by
  rw [sourced,sourced,sq,←integral_prod_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  simp only [entry,marksAt,independent,pow_zero,mul_one]
  rw [mul_add (e^2),neg_add,Real.exp_add,mul_add b,mul_add e,
    Complex.ofReal_add,add_mul,Complex.exp_add]
  push_cast
  ring

end UV.BandExchange

end

/-! Exact pathwise electric powers, before integration. No exchange of a series with an infinite moment is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] (P : ChartLaw Ω)
def electric (j n : ℕ) := 2*n+j

def coefficient (j n : ℕ) (q : Ω) : ℂ :=
  Complex.I^j * (-1:ℂ)^n * (bare P n j q:ℂ)/(n.factorial:ℂ)

theorem local_series (e : ℝ) (q : Ω) (j : ℕ) :
    HasSum (fun n => coefficient P j n q * (e:ℂ)^electric j n)
      ((Complex.I*e)^j*entry P j e 0 q) := by
  let a := (-(e^2*P.y q):ℝ)
  have s : HasSum (fun n : ℕ => (a:ℂ)^n/(n.factorial:ℂ)) (exp a:ℂ) := by
    rw [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ (a:ℂ)
  rw [entry,zero_mul,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,←mul_assoc]
  refine (s.mul_left ((Complex.I*e)^j*(marksAt P j q:ℂ))).congr_fun ?_
  intro n
  simp only [a,coefficient,bare,electric,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,
    pow_add,pow_mul,show -((e:ℂ)^2*↑(P.y q))=(-1:ℂ)*((e:ℂ)^2*↑(P.y q)) from
      (neg_one_mul _).symm,mul_pow]
  ring

theorem signed_vacuum (q : Ω) :
    -coefficient P 0 55 q = ((bare P 55 0 q / (Nat.factorial 55:ℝ):ℝ):ℂ) := by
  rw [coefficient,pow_zero,(show Odd 55 from ⟨27,rfl⟩).neg_one_pow]
  push_cast
  ring

theorem signed_response (q : Ω) :
    -coefficient P 2 59 q = -((bare P 59 2 q / (Nat.factorial 59:ℝ):ℝ):ℂ) := by
  rw [coefficient,Complex.I_sq,(show Odd 59 from ⟨29,rfl⟩).neg_one_pow]
  push_cast
  ring

theorem coefficient_int (h : full P) (j n : ℕ) :
    Integrable (coefficient P j n) P.μ :=
  ((h n j).ofReal.const_mul (Complex.I^j*(-1:ℂ)^n)).div_const _

theorem coefficient_norm {j : ℕ} (hj : Even j) (n : ℕ) (q : Ω) :
    ‖coefficient P j n q‖=bare P n j q/(n.factorial:ℝ) := by
  have p : 0≤bare P n j q := mul_nonneg (mark_nn P hj _) (pow_nonneg (P.py _) _)
  simp [coefficient,norm_div,norm_mul,norm_pow,Real.norm_of_nonneg p]

theorem coefficient_diverges {j : ℕ} (hj : Even j) {n : ℕ} (inf : absMass P n j=⊤) :
    ¬Integrable (coefficient P j n) P.μ := by
  intro i
  have v : Integrable (bare P n j) P.μ := by
    refine (i.norm.mul_const (n.factorial:ℝ)).congr ?_
    apply ae_of_all
    intro q
    rw [coefficient_norm P hj,div_mul_cancel₀ _ (by positivity)]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt v.2 |>.ne inf

end UV.BandExchange

end


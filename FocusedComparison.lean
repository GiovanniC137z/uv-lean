import UV.SwitchedFinishIncrement
import UV.NeutralTipContinuousPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import UV.ClosedFinishModel
import UV.ExchangeComparison
import UV.ExchangeVariance
import UV.ExchangeCoulomb
import UV.ClosedFinishCost
import UV.SwitchedProbeVariation
import UV.ExchangeDirectMass
import UV.SwitchedFinishIntegrable
import UV.SwitchedFinishJet
import UV.SelectionFinishField
import UV.ExchangeConnectedLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import UV.SwitchedFinishResult
import Mathlib.MeasureTheory.Integral.Prod
import UV.ExchangeProbe
import Mathlib.MeasureTheory.Integral.Pi
import UV.ClosedFinishFinite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import UV.ContinueTwoBandFourierRawCells
import UV.ContinueTwoBandFourierPolygonLifts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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

/-! The actual Fourier readout of each oriented edge in a common Hilbert space over all spatial momenta and carrier frequencies. -/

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
abbrev Fibre := EuclideanSpace ℂ (Fin 3)
abbrev Photon := Lp Fibre 2 spectralMeasure
variable {V r : ℝ}

def multiplier (d V : ℝ) (a : Mode) :=
  if a.1=0 then 0 else
    sqrt ((a.2^2+‖orderedTorusMomentum (fun _=>d) a.1‖^2)⁻¹/(2*π)/V)

def feature (d V : ℝ) (x z : Spatial) (r t : ℝ) (a : Mode) : Fibre :=
  multiplier d V a • chordCurrent (orderedTorusMomentum (fun _=>d) a.1) x z r t a.2

theorem feature_meas (d V : ℝ) (x z : Spatial) (r t : ℝ) : Measurable (feature d V x z r t) := by
  apply measurable_from_prod_countable_right
  intro k
  have w : Measurable (fun ν : ℝ => multiplier d V (k,ν)) := by
    by_cases h : k=0 <;> simp [multiplier,h]
    fun_prop
  have v : Measurable (fun ν:ℝ => chordCurrent (orderedTorusMomentum (fun _=>d) k) x z r t ν) :=
    UV.ClosedReturn.current_measurable (orderedTorusMomentum (fun _=>d) k)
      (x:=fun _ : ℝ=>x) (z:=fun _=>z) (r:=fun _=>r) (t:=fun _=>t) (ν:=id)
      measurable_const measurable_const measurable_const measurable_const measurable_id
  exact w.smul v

theorem feature_four (d : ℝ) (hv : 0<V) (x z : Fin 4→Spatial) (u t : Fin 4→ℝ) (a : Mode) :
    ‖∑ i,feature d V (x i) (z i) (u i) (t i) a‖^2=transverse d x z u t a / V := by
  unfold feature transverse exchangeFrequency exchangeCurrent
  rw [←Finset.smul_sum,norm_smul,mul_pow]
  dsimp only
  by_cases h : a.1=0
  · simp [multiplier,h]
  rw [multiplier,if_neg h,if_neg h,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  ring

theorem feature_mem (hd : 0<d) (hv : 0<V) (x z : Spatial) (hr : 0<r) (t : ℝ) :
    MemLp (feature d V x z r t) 2 spectralMeasure := by
  apply (memLp_two_iff_integrable_sq_norm (feature_meas d V x z r t).aestronglyMeasurable).mpr
  let X := fun _ : Fin 4 => x
  let Z := fun _ : Fin 4 => z
  let R := fun _ : Fin 4 => r
  let U := fun _ : Fin 4 => t
  have i : Integrable (transverse d X Z R U) spectralMeasure :=
    (exchange_frequency_mass hd hr X Z R U (fun _=>le_rfl)).1
  apply Integrable.congr ((i.div_const V).div_const 16)
  apply ae_of_all
  intro a
  change (transverse d X Z R U a/V)/16=‖feature d V x z r t a‖^2
  rw [←feature_four d hv]
  simp only [X,Z,R,U,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℝ,norm_smul]
  norm_num
  ring

def ray (hd : 0<d) (hv : 0<V) (x z : Spatial) (hr : 0<r) (t : ℝ) : Photon :=
  (feature_mem hd hv x z hr t).toLp _

theorem ray_value (hd : 0<d) (hv : 0<V) (x z : Spatial) (hr : 0<r) (t : ℝ) :
    (ray hd hv x z hr t : Mode → Fibre) =ᵐ[spectralMeasure] feature d V x z r t :=
  (feature_mem hd hv x z hr t).coeFn_toLp

end UV.BandExchange

end

/-! One Maxwell law for all simultaneous chords and both orientations. The Gaussian characteristic depends on the square of the sum, including all cross terms. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open ProbabilityTheory UV.WilsonCharge
variable {V : ℝ} {u : Fin 4→ℝ}
def rays (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial) (hu : ∀ i,0<u i) (t : Fin 4→ℝ) :=
  fun i => ray hd hv (x i) (z i) (hu i) (t i)

theorem rays_sum (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial) (hu : ∀ i,0<u i) (t : Fin 4→ℝ)
    (S : Finset (Fin 4)) :
    ∀ᵐ a ∂spectralMeasure,(∑ i∈S,rays hd hv x z hu t i) a =
      ∑ i∈S,feature d V (x i) (z i) (u i) (t i) a := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (rays hd hv x z hu t i) (∑ j∈s,rays hd hv x z hu t j),
      ray_value hd hv (x i) (z i) (hu i) (t i),ih] with a p q e
    rw [p,Pi.add_apply,e,rays,q]

theorem photon_norm (v : Photon) :
    ‖v‖^2 = ∫ a,‖v a‖^2 ∂spectralMeasure := by
  have hi := L2.integrable_inner (𝕜:=ℂ) v v
  have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) v v)
  rw [←integral_re hi] at e
  simpa only [←norm_sq_eq_re_inner] using e

theorem norm_rays (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial) (hu : ∀ i,0<u i) (t : Fin 4→ℝ) :
    ‖∑ i,rays hd hv x z hu t i‖^2/2=exchangeHalfVariance d V x z u t := by
  have eq : (fun a=>‖(∑ i,rays hd hv x z hu t i) a‖^2) =ᵐ[spectralMeasure]
      fun a => transverse d x z u t a/V := by
    filter_upwards [rays_sum hd hv x z hu t Finset.univ] with a h
    rw [h,feature_four d hv]
  have mass : (∫ a,transverse d x z u t a ∂spectralMeasure)=
      ∑' k,∫ ν,exchangeFrequency d x z u t k ν :=
    (exchange_frequency_mass hd
      (show 0<Finset.univ.inf' Finset.univ_nonempty u from (Finset.lt_inf'_iff ..).mpr fun i _ => hu i)
      x z u t (fun i => Finset.inf'_le _ (Finset.mem_univ i))).2.2
  rw [photon_norm,integral_congr_ae eq,integral_div,mass,exchangeHalfVariance]
  ring

def common (μ : Measure (Photon→ℝ)) :=
  IsProjectiveLimit (α:=fun _=>ℝ) μ (formCovariance Photon).family
theorem field_exists : ∃ μ,common μ := by
  obtain ⟨μ,h,_⟩ := selection_joint_realization Photon
  exact ⟨μ,h⟩

def amplitude (μ : Measure (Photon→ℝ)) (J : Fin 4→Photon) (G e : ℝ) :=
  (exp (-(e^2*G)):ℂ) * (∫ X,∏ i,Complex.exp (((e*X (J i):ℝ):ℂ)*Complex.I) ∂μ)

theorem shared_field {μ : Measure (Photon→ℝ)} (hμ : common μ)
    (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial) (hu : ∀ i,0<u i) (t : Fin 4→ℝ)
    (G e : ℝ) :
    amplitude μ (rays hd hv x z hu t) G e =
      (exp (-(e^2*(exchangeHalfVariance d V x z u t + G))):ℂ) := by
  rw [amplitude,selection_joint_current μ hμ,←Complex.ofReal_mul,←exp_add,←norm_rays hd hv x z hu t]
  congr 2
  ring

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
    unfold tested
    simp only [mul_assoc]
    exact iw.aestronglyMeasurable.mul me.aestronglyMeasurable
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
    simp only [fd]
    rw [ih px,ih (add_nonneg px ph.le),←integral_sub (tested_int iw mc pc ph px n)
      (tested_int iw mc pc ph (add_nonneg px ph.le) n),←integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    simp only [tested,cap]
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
  have i := tested_int iw mc pc ph (le_refl 0) n
  unfold tested at i
  simpa using i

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
  exact ae_of_all _ fun q=>mul_nonneg (pw q) (pow_nonneg (cap_bounds hk (pc q)).1 _)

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
theorem full_light (h : full P) : light P := fun j => by
  have i := h 0 j
  unfold bare at i
  simpa using i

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

/-! The individual creation and adjoint factors are evaluated before taking the common transverse expectation and Gauss contraction. -/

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

def factorAt (ℓ : ℤ) (θ : UnitAddCircle) (e b a : ℝ) (i : Fin 4) (v : ℝ) : ℂ :=
  let S := Complex.exp (↑(e*(b*a))*Complex.I)
  let Z := Complex.exp (↑(e*v)*Complex.I)
  if i=0 ∨ i=2 then fourier ℓ θ * S * Z
  else star (fourier ℓ θ * star S * star Z)

def wilson (ℓ : ℤ) (θ : UnitAddCircle) (e b : ℝ) (a v : Fin 4→ℝ) :=
  ∏ i,factorAt ℓ θ e b (a i) i (v i)

theorem wilson_character (ℓ : ℤ) (θ : UnitAddCircle) (e b : ℝ) (a v : Fin 4→ℝ) :
    wilson ℓ θ e b a v =
      Complex.exp (↑(e*(b*∑ i,a i))*Complex.I) * ∏ i,Complex.exp (↑(e*v i)*Complex.I) := by
  have h := (switched_character ℓ θ).2
  rw [fourier_zero] at h
  have c : fourier ℓ θ * star (fourier ℓ θ) = 1 := by rw [mul_comm];exact h
  have eq : Complex.exp (↑(e*(b*∑ i,a i))*Complex.I) =
      ∏ i,Complex.exp (↑(e*(b*a i))*Complex.I) := by
    rw [Finset.mul_sum,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [eq]
  let S := fun i => Complex.exp (↑(e*(b*a i))*Complex.I)
  let Z := fun i => Complex.exp (↑(e*v i)*Complex.I)
  have per (i : Fin 4) : factorAt ℓ θ e b (a i) i (v i) =
      (if i=0 ∨ i=2 then fourier ℓ θ else star (fourier ℓ θ)) * S i * Z i := by
    unfold factorAt S Z
    split_ifs
    · rfl
    · rw [star_mul,star_mul,star_star,star_star]
      ring
  unfold wilson
  simp_rw [per]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  have u : ∏ i:Fin 4,(if i=0 ∨ i=2 then fourier ℓ θ else star (fourier ℓ θ)) = 1 := by
    rw [Fin.prod_univ_four]
    change fourier ℓ θ * star (fourier ℓ θ) * fourier ℓ θ * star (fourier ℓ θ) = 1
    rw [c,one_mul,c]
  rw [u,one_mul]

def wilsonRead (μ : Measure (Photon→ℝ)) (J : Fin 4→Photon) (ℓ : ℤ)
    (θ : UnitAddCircle) (w G e b : ℝ) (a : Fin 4→ℝ) :=
  (w:ℂ) * (exp (-(e^2*G)):ℂ) *
    ∫ X,wilson ℓ θ e b a (fun i => X (J i)) ∂μ

theorem four_link {μ : Measure (Photon→ℝ)} (hμ : common μ)
    {V : ℝ} (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial)
    {u : Fin 4→ℝ} (hu : ∀ i,0<u i) (t : Fin 4→ℝ) (ℓ : ℤ) (θ : UnitAddCircle)
    (w G e b : ℝ) (a : Fin 4→ℝ) :
    wilsonRead μ (rays hd hv x z hu t) ℓ θ w G e b a =
      (w:ℂ) * (exp (-(e^2*(exchangeHalfVariance d V x z u t+G))):ℂ) *
        Complex.exp (↑(e*(b*∑ i,a i))*Complex.I) := by
  rw [wilsonRead,←shared_field hμ hd hv x z hu t]
  simp_rw [wilson_character]
  rw [integral_const_mul,amplitude]
  ring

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

/-! No independence is assumed between a depth band and subsequent radial motion. Their joint mass is uniform in the absolute start time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def originLaw (hT : 0<T) : Measure (Origin T) :=
  (volume : Measure ℝ).prod (neutralContinuousRadialLaw hT)

def originWindow (T ρ : ℝ) : Set (Origin T) :=
  {a | a.1∈Ioc (T/4) (T/2) ∧ a.2∈eventBand a.1 ρ ∧ edgeControl a.2}

theorem meas_control (T : ℝ) : MeasurableSet {r : RadialHistory T | edgeControl r} := by
  unfold edgeControl
  rw [Set.setOf_and]
  refine (measurableSet_le measurable_const meas_modulus).inter ?_
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (((meas_read _).sub (meas_read _)).abs) (meas_modulus.mul_const _)

theorem origin_meas (T ρ : ℝ) : MeasurableSet (originWindow T ρ) := by
  have ev : Continuous (fun a : Origin T => a.2.val a.1) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  exact (measurable_fst measurableSet_Ioc).inter
    (((ev.measurable measurableSet_Ioc).inter (measurableSet_le (osc_meas.comp measurable_snd)
      measurable_const)).inter (measurable_snd (meas_control T)))

theorem origin_bound (hT : 0<T) :
    ∃ R>0, ∃ A>0, ∀ ρ∈Ioc (0:ℝ) R,
      ENNReal.ofReal (A*ρ^5) ≤ originLaw hT (originWindow T ρ) := by
  haveI := neutral_continuous_radial_probability hT
  obtain ⟨R,hR,c,hc,h⟩ := band_probability hT
  refine ⟨R,hR,c*(T/4),by positivity,?_⟩
  intro ρ hρ
  have p := hρ.1
  rw [originLaw,Measure.prod_apply (origin_meas T ρ)]
  let μ := neutralContinuousRadialLaw hT
  calc
    _ = ∫⁻ _ in Ioc (T/4) (T/2),ENNReal.ofReal (c*ρ^5) := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      refine le_trans ?_ (setLIntegral_le_lintegral (Ioc (T/4) (T/2)) _)
      apply setLIntegral_mono' measurableSet_Ioc
      intro s hs
      have e : Prod.mk s ⁻¹' (originWindow T ρ) =ᵐ[μ] eventBand s ρ := by
        filter_upwards [modulus_edges hT] with r hr
        exact propext ⟨fun m => m.2.1,fun m => ⟨hs,m,hr⟩⟩
      have z := ENNReal.ofReal_le_ofReal (h ρ hρ s)
      rw [ofReal_measureReal] at z
      exact z.trans_eq (measure_congr e.symm)

end UV.BandExchange

end

/-! The three ordered gaps and three independent spatial lifts have dimensions three and nine. Keep the actual cell and winding count. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped Pointwise
open Module
variable {L : ℝ}

def gapSet (ρ : ℝ) : Set Gaps := Set.pi univ (fun _ => Ioc (ρ^8) (2*ρ^8))
def shapeSet (ρ : ℝ) : Set ExchangeShape := √ρ • exchangeWindow
def crossMarksLaw (L : ℝ) : Measure CrossMarks :=
  Measure.count.prod ((returnCellLaw (2*π/L)).prod volume)
def fullLaw (hT : 0<T) (L : ℝ) : Measure (Cross T) :=
  (originLaw hT).prod (volume.prod (crossMarksLaw L))
def crossLaw (hT : 0<T) (L : ℝ) := (fullLaw hT L).restrict (ordered T)

instance origin_sigma (hT : 0<T) : SigmaFinite (originLaw hT) := by
  haveI := neutral_continuous_radial_probability hT
  unfold originLaw
  infer_instance

instance exchange_shape_sigma : SigmaFinite (volume : Measure ExchangeShape) := by
  change SigmaFinite (Measure.pi (fun _ : Fin 3 => (volume : Measure Spatial)))
  infer_instance

instance marks_sigma (L : ℝ) : SigmaFinite (crossMarksLaw L) := by
  unfold crossMarksLaw
  infer_instance

instance full_sigma (hT : 0<T) (L : ℝ) : SigmaFinite (fullLaw hT L) := by
  unfold fullLaw
  infer_instance

theorem shape_meas {ρ : ℝ} (p : 0<ρ) : MeasurableSet (shapeSet ρ) := by
  have e : shapeSet ρ = (fun y : ExchangeShape => (√ρ)⁻¹ • y) ⁻¹' exchangeWindow := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      change (√ρ)⁻¹ • (√ρ • u) ∈ exchangeWindow
      rwa [inv_smul_smul₀ (sqrt_pos.mpr p).ne']
    · intro h
      exact ⟨_,h,smul_inv_smul₀ (sqrt_pos.mpr p).ne' _⟩
  rw [e]
  exact exchange_window_positive.1.measurableSet.preimage (by fun_prop)

theorem shape_volume (ρ : ℝ) :
    volume (shapeSet ρ)=ENNReal.ofReal ((√ρ)^9)*volume exchangeWindow := by
  have f : finrank ℝ ExchangeShape = 9 := by
    rw [show finrank ℝ ExchangeShape = ∑ _ : Fin 3,finrank ℝ Spatial from
      Module.finrank_pi_fintype ℝ (M:=fun _ : Fin 3 => Spatial)]
    norm_num [Spatial,finrank_euclideanSpace_fin]
  rw [shapeSet,Measure.addHaar_smul_of_nonneg volume (sqrt_nonneg ρ),f]

theorem gaps_meas (ρ : ℝ) : MeasurableSet (gapSet ρ) :=
  MeasurableSet.pi (Set.countable_univ) fun _ _ => measurableSet_Ioc

theorem gaps_volume (ρ : ℝ) : volume (gapSet ρ)=ENNReal.ofReal (ρ^24) := by
  rw [gapSet,volume_pi_pi]
  simp only [Real.volume_Ioc,show 2*ρ^8-ρ^8=ρ^8 by ring,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,←ENNReal.ofReal_pow (by positivity : 0≤ρ^8),←pow_mul]

theorem base_cell (hL : 0<L) : exchangeBaseWindow L ⊆ returnCell (2*π/L) := by
  intro x hx i
  have a : |x i| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x i)
  have b := abs_lt.mp (a.trans_lt hx.1)
  rw [show π/(2*π/L)=L/2 by field_simp]
  exact ⟨by linarith,by linarith⟩

def patchMark (L ρ : ℝ) : Set CrossMarks :=
  ({0} : Set OrderedHopWinding) ×ˢ (exchangeBaseWindow L ×ˢ shapeSet ρ)

theorem patchMark_meas (hL : 0<L) {ρ : ℝ} (p : 0<ρ) : MeasurableSet (patchMark L ρ) :=
  (measurableSet_singleton _).prod ((exchange_base_positive hL).1.measurableSet.prod (shape_meas p))

theorem patch_volume (hL : 0<L) (ρ : ℝ) :
    crossMarksLaw L (patchMark L ρ)=volume (exchangeBaseWindow L) *
      (ENNReal.ofReal ((√ρ)^9)*volume exchangeWindow) := by
  rw [crossMarksLaw,patchMark,Measure.prod_prod,Measure.prod_prod,returnCellLaw,
    Measure.restrict_apply (exchange_base_positive hL).1.measurableSet,inter_eq_left.mpr (base_cell hL),
    shape_volume,Measure.count_singleton,one_mul]

end UV.BandExchange

end

/-! Reorder start time, path, three gaps and marks without treating any two depths as independent. -/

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
variable {L : ℝ}

def chart (T s : ℝ) (g : Gaps) :=
  0<s ∧ (∀ i,0<g i) ∧ s+g 0+g 1+g 2<T

def packCross (s : ℝ) (g : Gaps) (p : RadialHistory T) (w : CrossMarks) : Cross T := ((s,p),g,w)

theorem regroup (hT : 0<T) (L : ℝ) {F : Cross T → ℝ≥0∞} (mf : Measurable F) :
    (∫⁻ q,F q ∂fullLaw hT L)=
      ∫⁻ s,∫⁻ g,∫⁻ p,∫⁻ w,F (packCross s g p w) ∂crossMarksLaw L ∂neutralContinuousRadialLaw hT := by
  haveI := neutral_continuous_radial_probability hT
  let μ := neutralContinuousRadialLaw hT
  let ν := crossMarksLaw L
  let K (q : Origin T) := ∫⁻ a,F (q,a) ∂(volume.prod ν)
  have mK : Measurable K := mf.lintegral_prod_right'
  rw [fullLaw,lintegral_prod _ mf.aemeasurable]
  change (∫⁻ q,K q ∂(volume.prod μ))=_
  rw [lintegral_prod _ mK.aemeasurable]
  apply lintegral_congr
  intro s
  let G (p : RadialHistory T) (g : Gaps) := ∫⁻ a,F (packCross s g p a) ∂ν
  have mG : Measurable (Function.uncurry G) := by
    have m : Measurable (fun q : (RadialHistory T×Gaps)×CrossMarks => F (packCross s q.1.2 q.1.1 q.2)) :=
      mf.comp (by unfold packCross; fun_prop)
    exact m.lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ:=μ) (ν:=volume) (f:=G) mG.aemeasurable)
  apply lintegral_congr
  intro p
  exact lintegral_prod _ (mf.comp (measurable_prodMk_left (x:=(s,p)))).aemeasurable

def gapCube (T : ℝ) : Set Gaps := Set.pi univ (fun _ => Ioc 0 T)

theorem chart_bounds {s : ℝ} {g : Gaps} (h : chart T s g) : s∈Ioc 0 T ∧ g∈gapCube T := by
  have a := h.1
  have b := h.2.1
  have c := h.2.2
  refine ⟨⟨a,by linarith [b 0,b 1,b 2]⟩,?_⟩
  intro i _
  refine ⟨b i,?_⟩
  fin_cases i
  · change g 0≤T
    linarith only [a,c,b 1,b 2]
  · change g 1≤T
    linarith only [a,c,b 0,b 2]
  · change g 2≤T
    linarith only [a,c,b 0,b 1]

theorem cross_finite (hT : 0<T) (L : ℝ) {F : Cross T → ℝ≥0∞} (mf : Measurable F)
    {M : ℝ≥0∞} (m : M≠⊤)
    (bd : ∀ s g,chart T s g →
      (∫⁻ p,∫⁻ w,F (packCross s g p w) ∂crossMarksLaw L ∂neutralContinuousRadialLaw hT)≤M) :
    (∫⁻ q,F q ∂crossLaw hT L) < ⊤ := by
  let A := Ioc (0:ℝ) T
  let D := gapCube T
  have ms : MeasurableSet A := measurableSet_Ioc
  have mg : MeasurableSet D := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioc
  have finite : volume D ≠ ⊤ := by
    unfold D gapCube
    rw [volume_pi_pi]
    simp [Real.volume_Ioc]
  rw [crossLaw,←lintegral_indicator (ordered_meas T),regroup hT L (mf.indicator (ordered_meas T))]
  have z : (∫⁻ s,A.indicator (fun _ => ∫⁻ g,D.indicator (fun _ => M) g) s)<⊤ := by
    rw [lintegral_indicator ms,lintegral_indicator mg,lintegral_const,Measure.restrict_apply_univ,
      lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top m.lt_top finite.lt_top)
      (by change volume (Ioc (0:ℝ) T)<⊤; simp)
  refine lt_of_le_of_lt ?_ z
  apply lintegral_mono
  intro s
  by_cases hs : s∈A
  · rw [indicator_of_mem hs]
    apply lintegral_mono
    intro g
    by_cases h : chart T s g
    · rw [indicator_of_mem (show g∈D from (chart_bounds h).2)]
      apply le_trans _ (bd s g h)
      exact lintegral_mono fun p => lintegral_mono fun w => le_of_eq (indicator_of_mem
        (show packCross s g p w∈ordered T from h) F)
    · have h' (p : RadialHistory T) (w : CrossMarks) : packCross s g p w∉ordered T := h
      simp only [indicator_of_notMem (h' _ _),lintegral_zero,zero_le]
  · have h' (g : Gaps) (p : RadialHistory T) (w : CrossMarks) : packCross s g p w∉ordered T :=
      fun h => hs (chart_bounds (s:=s) (g:=g) (T:=T) h).1
    simp only [indicator_of_notMem hs,indicator_of_notMem (h' _ _ _),lintegral_zero,le_refl]

end UV.BandExchange

end

/-! Reserve half of each heat exponent before summing all winding sectors. The remaining Gaussian controls every finite length mark. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.density_formula from UV.ExchangeDirectMass
open private UV.ClosedReturn.density_cap from UV.SwitchedReturnHeat

def heat (κ u : ℝ) (z : Spatial) := twoBandDisplacementDensity (sqrt (κ*u)) z
def broaden : ℝ := (2:ℝ)^(3/2:ℝ)
def rate (κ : ℝ) := (64*κ)⁻¹
def length4 (z : Fin 4→Spatial) := ∑ i, ‖z i‖
def energy4 (z : Fin 4→Spatial) := ∑ i, ‖z i‖^2

theorem heat_nn (κ u : ℝ) (z : Spatial) : 0≤heat κ u z := by unfold heat twoBandDisplacementDensity; positivity
theorem broaden_pos : 0<broaden := by unfold broaden; positivity
theorem rate_pos (hk : 0<κ) : 0<rate κ := by unfold rate; positivity

theorem heat_broaden (hk : 0<κ) {u : ℝ} (hu : u∈Ioc (0:ℝ) 1) (z : Spatial) :
    exp ((8*κ)⁻¹*‖z‖^2)*heat κ u z ≤ broaden * heat (2*κ) u z := by
  have p := hu.1
  let A := ((4*π*(κ*u))^(3/2:ℝ))⁻¹
  have hA : 0≤A := by unfold A; positivity
  have e : broaden * heat (2*κ) u z = A*exp (-(‖z‖^2/(8*κ*u))) := by
    unfold broaden heat A
    rw [UV.ClosedReturn.density_formula (by positivity),show 4*π*(2*κ*u)=2*(4*π*(κ*u)) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),mul_inv_rev,
      show 4*(2*κ)*u=8*κ*u by ring]
    field_simp
  rw [e,heat,UV.ClosedReturn.density_formula (by positivity),mul_left_comm,←exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA
  have b := mul_le_of_le_one_right (sq_nonneg ‖z‖) hu.2
  field_simp
  linarith

theorem four_broaden (hk : 0<κ) (u : Fin 4→ℝ) (hu : ∀ i,u i∈Ioc (0:ℝ) 1) (z : Fin 4→Spatial) :
    exp ((8*κ)⁻¹*energy4 z)*(∏ i,heat κ (u i) (z i)) ≤
      broaden^4*(∏ i,heat (2*κ) (u i) (z i)) := by
  have b := Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => mul_nonneg (exp_nonneg _) (heat_nn κ (u i) (z i)))
    (fun i _ => heat_broaden hk (hu i) (z i))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    energy4,Finset.mul_sum,Real.exp_sum] using b

theorem sum_geom (z : Fin 4→Spatial) :
    length4 z+‖∑ i,z i‖^2≤2+8*energy4 z := by
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.univ : Finset (Fin 4)) z) 2
  unfold length4 energy4
  simp only [Fin.sum_univ_four] at *
  let x := ‖z 0‖
  let y := ‖z 1‖
  let w := ‖z 2‖
  let v := ‖z 3‖
  nlinarith only [a,sq_nonneg (x-y),sq_nonneg (w-v),sq_nonneg (x+y-(w+v)),
    sq_nonneg (x-1/2),sq_nonneg (y-1/2),sq_nonneg (w-1/2),sq_nonneg (v-1/2),
    sq_nonneg x,sq_nonneg y,sq_nonneg w,sq_nonneg v]

def reserve (κ : ℝ) (j : ℕ) :=
  ((j.factorial:ℝ)/(rate κ)^j)*exp (2*rate κ)*broaden^4

theorem reserve_pos (hk : 0<κ) (j : ℕ) : 0<reserve κ j := by
  have := rate_pos hk
  have := broaden_pos
  unfold reserve
  positivity

theorem wind_reserve (hk : 0<κ) (j : ℕ) (u : Fin 4→ℝ) (hu : ∀ i,u i∈Ioc (0:ℝ) 1) (z : Fin 4→Spatial) :
    length4 z ^ j * (∏ i,heat κ (u i) (z i)) ≤
      reserve κ j * exp (-rate κ * ‖∑ i,z i‖^2) * (∏ i,heat (2*κ) (u i) (z i)) := by
  have pc := rate_pos hk
  let c := rate κ
  let A := (j.factorial:ℝ)/c^j
  let Q := energy4 z
  let F := ∏ i,heat κ (u i) (z i)
  let H := ∏ i,heat (2*κ) (u i) (z i)
  let W := exp (-c * ‖∑ i,z i‖^2)
  have pA : 0≤A := by dsimp [A,c]; positivity
  have pF : 0≤F := Finset.prod_nonneg fun _ _ => heat_nn ..
  have pW : 0≤W := exp_nonneg _
  have pL : 0≤length4 z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have b : length4 z^j * exp (-(c*length4 z)) ≤ A := UV.pow_mul_exp_neg_le pc pL j
  have e : length4 z^j ≤ A * exp (c*length4 z) := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at b
    exact b
  have g : exp (c*length4 z) ≤ exp (2*c) * W * exp ((8*κ)⁻¹*Q) := by
    unfold W Q
    rw [←exp_add,←exp_add,exp_le_exp,show (8*κ)⁻¹=8*c by unfold c rate; field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_left (sum_geom z) pc.le]
  calc
    _ ≤ A * (exp (2*c)*W*exp ((8*κ)⁻¹*Q)) * F :=
      mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left g pA)) pF
    _ = A * exp (2*c) * W * (exp ((8*κ)⁻¹*Q)*F) := by ring
    _ ≤ A * exp (2*c) * W * (broaden^4*H) :=
      mul_le_mul_of_nonneg_left (four_broaden hk u hu z) (by positivity)
    _ = _ := by dsimp only [A,W,reserve,c,H]; ring

end UV.BandExchange

end

/-! Integrate all three independent heat densities, the base and winding. Only one stationary inverse power remains. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.density_cap from UV.SwitchedReturnHeat
variable {L : ℝ}

def liftHeat (κ : ℝ) (u : Fin 4→ℝ) (y : ExchangeShape) :=
  ∏ i : Fin 3,heat (2*κ) (u i.castSucc) (y i)

def markBudget (κ L : ℝ) (u : Fin 4→ℝ) (q : CrossMarks) :=
  orderedHopWindingGaussian (rate κ) L 0 q.1 *
    (1 * liftHeat κ u q.2.2)

def heatC (κ : ℝ) (j : ℕ) :=
  reserve κ j * ((4*π*(2*κ))^(3/2:ℝ))⁻¹

theorem heatC_pos (hk : 0<κ) (j : ℕ) : 0<heatC κ j :=
  mul_pos (reserve_pos hk _) (by positivity)

theorem mass_lifts (hk : 0<κ) {u : Fin 4→ℝ} (hu : ∀ i,0<u i) :
    (∫ y,liftHeat κ u y)=1 := by
  let f (i : Fin 3) (z : Spatial) := heat (2*κ) (u i.castSucc) z
  have h (i : Fin 3) : (∫ z,f i z)=1 := twoBand_displacement_density_mass
    (sqrt_pos.mpr (mul_pos (by positivity) (hu _)))
  change (∫ y : ExchangeShape,∏ i,f i (y i))=_
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin 3 => Spatial) f]
  simp [h]

theorem markBudget_nn (κ L : ℝ) (u : Fin 4→ℝ) (q : CrossMarks) : 0≤markBudget κ L u q :=
  mul_nonneg (exp_nonneg _) (mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => heat_nn ..))

theorem mark_mass (hk : 0<κ) (hL : 0<L) :
    ∃ M : ℝ,0≤M ∧ ∀ u : Fin 4→ℝ,(∀ i,0<u i) →
      Integrable (markBudget κ L u) (crossMarksLaw L) ∧
      (∫ q,markBudget κ L u q ∂crossMarksLaw L)=M := by
  let W := orderedHopWindingGaussian (rate κ) L 0
  let ν := returnCellLaw (2*π/L)
  have nn (k) : 0≤W k := exp_nonneg _
  have i : Integrable W Measure.count := integrable_count_iff.mpr
    ((orderedHop_winding_summable (rate_pos hk) hL 0).congr fun k => (Real.norm_of_nonneg (nn k)).symm)
  refine ⟨(∫ k,W k ∂Measure.count)*((∫ _ : Spatial,(1:ℝ) ∂ν)*1),
    mul_nonneg (integral_nonneg nn) (mul_nonneg (integral_nonneg fun _=>zero_le_one) zero_le_one),?_⟩
  intro u hu
  have mass := mass_lifts hk hu
  have h : Integrable (liftHeat κ u) := Integrable.of_integral_ne_zero (by rw [mass]; norm_num)
  refine ⟨i.mul_prod ((integrable_const (μ:=ν) (1:ℝ)).mul_prod h),?_⟩
  change (∫ q,W q.1*((1:ℝ)*liftHeat κ u q.2.2) ∂Measure.count.prod (ν.prod volume))=_
  rw [integral_prod_mul W (fun a : Spatial × ExchangeShape => (1:ℝ)*liftHeat κ u a.2),
    integral_prod_mul (fun _ : Spatial => (1:ℝ)) (liftHeat κ u),mass]

theorem heat_triangle (hk : 0<κ) {L : ℝ} (flip : Bool) (q : Cross T)
    (hu : ∀ i,depth flip q i∈Ioc (0:ℝ) 1) (j : ℕ) :
    length4 (step L q)^j * spatial L κ flip q ≤
      (heatC κ j * (depth flip q 3)^(-(3/2):ℝ))*markBudget κ L (depth flip q) q.2.2 := by
  let u := depth flip q
  let W := orderedHopWindingGaussian (rate κ) L 0 (wind q)
  let K := ((4*π*(2*κ))^(3/2:ℝ))⁻¹
  have e : exp (-rate κ * ‖∑ i,step L q i‖^2)=W := by
    rw [loop_closes]
    simp [W,orderedHopWindingGaussian]
  have v := wind_reserve hk j u hu (step L q)
  rw [e] at v
  have split : ∏ i,heat (2*κ) (u i) (step L q i) =
      liftHeat κ u (shape q) * heat (2*κ) (u 3) (step L q 3) := by
    simp [Fin.prod_univ_four,liftHeat,Fin.prod_univ_three,step,exchangeEdges]
  rw [split] at v
  have c : heat (2*κ) (u 3) (step L q 3) ≤ K*(u 3)^(-(3/2):ℝ) :=
    UV.ClosedReturn.density_cap (by positivity) (hu _).1 le_rfl _
  have h : 0≤liftHeat κ u (shape q) := Finset.prod_nonneg fun _ _ => heat_nn ..
  apply v.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c h)
    (mul_nonneg (reserve_pos hk j).le (show 0≤W from exp_nonneg _))).trans_eq
  dsimp only [K,W,markBudget,heatC,u,shape,wind]
  ring

end UV.BandExchange

end

/-! The unmarked and any probe-only crossed measures are finite on the whole slab. Spatial averaging uses one endpoint marginal. -/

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
open UV.OpticalCurrentCone
variable {L : ℝ}

theorem probe_cap (hT : 0<T) (L : ℝ) (B : SlabProbe T) (flip : Bool) (q : Cross T) :
    |crossedProbe hT L B flip q|≤‖B‖*length4 (step L q) := by
  unfold crossedProbe length4
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => probe_chord_bound ..)

theorem weight_cap (hm : 0<m) (L κ : ℝ) (ℓ : ℤ) (flip : Bool)
    {q : Cross T} (hq : q∈ordered T) : crossedWeight L κ m ℓ flip q ≤ spatial L κ flip q := by
  have h := hq.2.1
  have p : 0≤massTime q := by unfold massTime; linarith only [h 0,h 1,h 2]
  have e : 0≤crossedAng q := by rw [crossedAng_eq hq]; exact ang_nn ..
  exact mul_le_of_le_one_left (spatial_nn ..) (mul_le_one₀
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (exp_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

theorem mass_major (hT : 0<T) (hk : 0<κ) (hm : 0<m) (L : ℝ)
    (ℓ : ℤ) (B : SlabProbe T) (flip : Bool) (j : ℕ) {q : Cross T} (hq : q∈ordered T)
    (hu : ∀ i,depth flip q i∈Ioc (0:ℝ) 1) :
    ‖crossedTerm hT L κ m ℓ B flip 0 j q‖ ≤
      ((‖B‖^j*heatC κ j)*(depth flip q 3)^(-(3/2):ℝ))*markBudget κ L (depth flip q) q.2.2 := by
  rw [crossedTerm,pow_zero,mul_one,norm_mul,Real.norm_of_nonneg (crossedWeight_nn ..),
    norm_pow,Real.norm_eq_abs]
  have l := pow_le_pow_left₀ (abs_nonneg _) (probe_cap hT L B flip q) j
  refine (mul_le_mul (weight_cap hm L κ ℓ flip hq) l (by positivity) (spatial_nn ..)).trans ?_
  rw [mul_pow]
  calc
    _ = ‖B‖^j*(length4 (step L q)^j*spatial L κ flip q) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (heat_triangle hk flip q hu j)
      (pow_nonneg (norm_nonneg B) _)).trans_eq (by ring)

theorem integrated_marks (hT : 0<T) (hk : 0<κ) (hm : 0<m) (hL : 0<L)
    (ℓ : ℤ) (B : SlabProbe T) (flip : Bool) (j : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ s g,chart T s g → ∀ᵐ p ∂neutralContinuousRadialLaw hT,
      (∫⁻ w,ENNReal.ofReal ‖crossedTerm hT L κ m ℓ B flip 0 j (packCross s g p w)‖ ∂crossMarksLaw L)
        ≤ ENNReal.ofReal (A*((depth flip (packCross s g p 0) 3)^(-(3/2):ℝ))) := by
  obtain ⟨M,hM,h⟩ := mark_mass hk hL
  let K := ‖B‖^j*heatC κ j
  have k : 0≤K := mul_nonneg (by positivity) (heatC_pos hk _).le
  refine ⟨K*M,mul_nonneg k hM,?_⟩
  intro s g hg
  filter_upwards [neutral_continuous_radial_wall hT] with p hp
  let u := depth flip (packCross s g p 0)
  have ok (w : CrossMarks) : packCross s g p w ∈ ordered T := hg
  have hu (i) : u i∈Ioc (0:ℝ) 1 :=
    ⟨p.property _ (times_valid (ok 0) flip i),hp _ (times_valid (ok 0) flip i)⟩
  obtain ⟨iH,mass⟩ := h u (fun i => (hu i).1)
  let C := K*(u 3)^(-(3/2):ℝ)
  have c : 0≤C := mul_nonneg k (rpow_nonneg (hu 3).1.le _)
  calc
    _ ≤ ∫⁻ w,ENNReal.ofReal (C*markBudget κ L u w) ∂crossMarksLaw L :=
      lintegral_mono fun w => ENNReal.ofReal_le_ofReal (mass_major hT hk hm L ℓ B flip j (ok w) hu)
    _ = _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal (iH.const_mul C)
        (.of_forall fun _ => mul_nonneg c (markBudget_nn ..)),integral_const_mul,mass]
      exact congrArg ENNReal.ofReal (by dsimp only [C,u];ring)

theorem crossed_probe_integrable (hT : 0<T) (hk : 0<κ) (hm : 0<m) (hL : 0<L)
    (ℓ : ℤ) (B : SlabProbe T) (flip : Bool) (j : ℕ) :
    Integrable (crossedTerm hT L κ m ℓ B flip 0 j) (crossLaw hT L) := by
  obtain ⟨A,_,h⟩ := integrated_marks hT hk hm hL ℓ B flip j
  have mt := crossedTerm_meas hT L κ m ℓ B flip 0 j
  let f := fun r : ℝ => A*r^(-(3/2):ℝ)
  have mf : Measurable f := by unfold f; fun_prop
  have i : Integrable f (quarticRadiusLaw neutralChargeDensity) :=
    (exchange_stationary_inverse (q:=3/2) (by norm_num)).const_mul A
  refine ⟨mt.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [←ofReal_norm_eq_enorm]
  apply cross_finite hT L mt.norm.ennreal_ofReal (M:=∫⁻ r,ENNReal.ofReal (f r)
    ∂quarticRadiusLaw neutralChargeDensity) ((lintegral_ofReal_le_lintegral_enorm _).trans_lt i.2).ne
  intro s g hg
  apply (lintegral_mono_ae (h s g hg)).trans
  let p₀ : RadialHistory T := ⟨ContinuousMap.const ℝ 1,fun _ _ => zero_lt_one⟩
  let t := crossTime flip (packCross s g p₀ 0) 3
  rw [←neutral_continuous_radial_marginal hT t,
    lintegral_map mf.ennreal_ofReal (meas_read t)]
  exact le_rfl

end UV.BandExchange

end

/-! The exact critical exponent. Two transverse insertions cost two powers of the radius and move the electric order from 110 to 120. -/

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

def windowVol (ρ : ℝ) := ρ^5 * (ρ^24*(√ρ)^9)
def critical (j : ℕ) := 55+2*j

theorem windowVol_pos {ρ : ℝ} (p : 0<ρ) : 0<windowVol ρ := by unfold windowVol; positivity

theorem critical_identity {ρ : ℝ} (p : 0<ρ) (j : ℕ) (a b c d : ℝ) :
    a*b*c^critical j*d^j =
      ρ^5*ρ^24*a*(b/(√ρ)^3)*(c/√ρ)^critical j*(d*ρ)^j := by
  have h := Real.sqrt_pos.mpr p
  let s := √ρ
  have e : ρ=s^2 := (Real.sq_sqrt p.le).symm
  change _=ρ^5*ρ^24*a*(b/s^3)*(c/s)^critical j*(d*ρ)^j
  rw [e]
  simp only [critical,pow_add,pow_mul,mul_pow,div_pow]
  have ps : 0<s := h
  field_simp

theorem critical_cost {ρ a b c d A B C D : ℝ} (p : 0<ρ) (j : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (a' : a≤A) (b' : b/(√ρ)^3≤(√ρ)^9*B) (c' : c/√ρ≤C) (d' : d*ρ≤D) :
    a*b*c^critical j*d^j ≤ windowVol ρ * (A*B*C^critical j*D^j) := by
  rw [critical_identity p]
  have h1 := mul_le_mul_of_nonneg_left a' (by positivity : 0≤ρ^5*ρ^24)
  have h2 := mul_le_mul h1 b' (by positivity) (by have := ha.trans_le a'; positivity)
  have h3 := mul_le_mul h2 (pow_le_pow_left₀ (by positivity) c' (critical j)) (by positivity)
    ((show 0≤ρ^5*ρ^24*a*(b/(√ρ)^3) by positivity).trans h2)
  apply (mul_le_mul h3 (pow_le_pow_left₀ (by positivity) d' j) (by positivity)
    ((mul_nonneg (show 0≤ρ^5*ρ^24*a*(b/(√ρ)^3) by positivity)
      (pow_nonneg (show 0≤c/√ρ by positivity) _)).trans h3)).trans_eq
  unfold windowVol
  ring

theorem heat_patch {κ : ℝ} (hk : 0<κ) :
    ∃ b>0, ∀ {ρ : ℝ},0<ρ → ∀ y∈exchangeWindow, ∀ u : Fin 4→ℝ, (∀ i,u i∈Icc (ρ/2) (2*ρ)) →
    b/(√ρ)^3 ≤ (√ρ)^9 * ∏ i,twoBandDisplacementDensity (sqrt (κ*u i)) (√ρ • exchangeEdges y i) := by
  obtain ⟨b,hb,heat⟩ := exchange_heat_window hk 6
  refine ⟨b,hb,?_⟩
  intro ρ hρ y hy u depths
  have z := heat hρ (fun i => u i/ρ) (exchangeEdges y) (fun i =>
    ⟨(le_div_iff₀ hρ).mpr (by linarith [(depths i).1]),
      (div_le_iff₀ hρ).mpr (by linarith [(depths i).2])⟩) (exchange_length_bound hy)
  have cancel (i) : ρ*(u i/ρ)=u i := by field_simp
  simpa only [cancel] using z

theorem point_floor (hT : 0<T) {L : ℝ} (hL : 0<L) (hk : 0<κ) (hm : 0<m) (ℓ : ℤ) (j : ℕ) :
    ∃ R>0, ∃ C>0, ∀ ρ∈Ioc (0:ℝ) R, ∀ q : Cross T, q∈ordered T →
      wind q=0 → base q∈exchangeBaseWindow L →
      (∃ y∈exchangeWindow, shape q=√ρ • y) →
      stopAt q-beginAt q≤6*ρ^8 →
      (∀ v∈Icc (beginAt q) (stopAt q),(path q).val v∈Icc (ρ/2) (2*ρ)) →
      ∀ flip : Bool,C ≤ windowVol ρ *
        crossedTerm hT L κ m ℓ (exchangeSineProbe L T) flip (critical j) j q := by
  let δ := 2*π/L
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨r₁,p₁,c,hc,variance⟩ := exchange_variance_floor hδ (pow_pos hL 3)
  obtain ⟨r₂,p₂,probe⟩ := exchange_probe_floor hL
  obtain ⟨b,hb,heat⟩ := heat_patch hk
  let a := exp (-(4*m*T))*exp (-6144*(ℓ:ℝ)^2)
  have ha : 0<a := by unfold a; positivity
  refine ⟨min r₁ r₂,lt_min p₁ p₂,a*b*c^critical j*(δ/4)^j,by positivity,?_⟩
  intro ρ hρ q hq w hx e short ok flip
  obtain ⟨y,hy,shape_eq⟩ := e
  have p := hρ.1
  have depths (i : Fin 4) : depth flip q i∈Icc (ρ/2) (2*ρ) :=
    ok _ (in_span hq flip i)
  apply critical_cost p j ha hb hc (by positivity)
  · exact mul_le_mul (mass_cap hq hm) (crossed_clock_floor hq p short ℓ ok) (exp_nonneg _) (exp_nonneg _)
  · rw [spatial,step_scale L w shape_eq]
    exact heat p y hy (depth flip q) depths
  · have v := variance ρ ⟨p,hρ.2.trans (min_le_left ..)⟩ y hy (base q)
      (depth flip q) (crossTime flip q) depths
    unfold crossedCost crossedPhoton
    rw [start_scale shape_eq,step_scale L w shape_eq]
    exact v.trans (le_add_of_nonneg_right (gaussAction_nn _ (pow_pos hL 3) ..))
  · unfold crossedProbe
    rw [start_scale shape_eq,step_scale L w shape_eq]
    exact probe ρ ⟨p,hρ.2.trans (min_le_right ..)⟩ y hy (base q) hx
      (boundedTime hT flip q) (depth flip q) (fun i => ⟨(half_pos p).le.trans (depths i).1,(depths i).2⟩)

end UV.BandExchange

end

/-! A genuine subset of the joint hopping measure, with the neutral radial process and zero winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {L : ℝ}
def patch (T L ρ : ℝ) : Set (Cross T) :=
  originWindow T ρ ×ˢ (gapSet ρ ×ˢ patchMark L ρ)

theorem patch_meas (T : ℝ) (hL : 0<L) {ρ : ℝ} (p : 0<ρ) : MeasurableSet (patch T L ρ) :=
  (origin_meas ..).prod ((gaps_meas _).prod (patchMark_meas hL p))

def small (T : ℝ) := min (1/2) (T/24)
theorem small_pos (hT : 0<T) : 0<small T := by unfold small; positivity

theorem patch_span (hT : 0<T) {ρ : ℝ} (p : ρ∈Ioc (0:ℝ) (small T))
    {q : Cross T} (h : q∈patch T L ρ) :
    q∈ordered T ∧ stopAt q-beginAt q≤6*ρ^8 ∧
      ∀ v∈Icc (beginAt q) (stopAt q),(path q).val v ∈ Icc (ρ/2) (2*ρ) := by
  have g (i) : gaps q i ∈ Ioc (ρ^8) (2*ρ^8) := h.2.1 i (mem_univ _)
  have b : beginAt q∈Ioc (T/4) (T/2) := h.1.1
  have p₁ := p.2.trans (min_le_left (1/2) (T/24))
  have p₂ := p.2.trans (min_le_right (1/2) (T/24))
  have z := pow_le_of_le_one p.1.le (show ρ≤1 by linarith) (by decide : (8:ℕ) ≠ 0)
  have len : stopAt q-beginAt q≤6*ρ^8 := by
    unfold stopAt third second
    linarith only [(g 0).2,(g 1).2,(g 2).2]
  have ok : q∈ordered T := ⟨by linarith only [b.1,hT],
    fun i => (pow_pos p.1 8).trans (g i).1, by linarith only [len,b.2,z,p₂,hT]⟩
  refine ⟨ok,len,?_⟩
  intro v hv
  exact band_path hT (r:=path q) h.1.2.2
    (s:=beginAt q) ⟨ok.1.le,by linarith only [b.2,hT]⟩
    ⟨ok.1.le.trans hv.1,hv.2.trans ok.2.2.le⟩ ⟨p.1,p₁⟩ h.1.2.1
    (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv.1)]; linarith only [hv.2,len])

def patchConstant (L c : ℝ) :=
  ENNReal.ofReal c * (volume (exchangeBaseWindow L)*volume exchangeWindow)

theorem patchConstant_pos (hL : 0<L) {c : ℝ} (hc : 0<c) : 0<patchConstant L c :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
    (ENNReal.mul_pos (exchange_base_positive hL).2.ne' exchange_window_positive.2.ne').ne'

theorem patch_mass (hT : 0<T) (hL : 0<L) :
    ∃ R>0, ∃ c : ℝ≥0∞,0<c ∧ ∀ ρ∈Ioc (0:ℝ) R,
      c*ENNReal.ofReal (windowVol ρ) ≤ crossLaw hT L (patch T L ρ) := by
  obtain ⟨R,hR,a,ha,o⟩ := origin_bound hT
  refine ⟨min R (small T),lt_min hR (small_pos hT),patchConstant L a,patchConstant_pos hL ha,?_⟩
  intro ρ p
  have b := o ρ ⟨p.1,p.2.trans (min_le_left ..)⟩
  have sub : patch T L ρ ⊆ ordered T := fun _ h => (patch_span hT
    ⟨p.1,p.2.trans (min_le_right ..)⟩ h).1
  rw [crossLaw,Measure.restrict_apply (patch_meas T hL p.1),inter_eq_left.mpr sub,
    patch,fullLaw,Measure.prod_prod,Measure.prod_prod,patch_volume hL,gaps_volume]
  apply le_trans _ (mul_le_mul_right' b _)
  have hp := p.1
  rw [patchConstant,windowVol,ENNReal.ofReal_mul ha.le,ENNReal.ofReal_mul (pow_nonneg hp.le _),
    ENNReal.ofReal_mul (pow_nonneg hp.le _)]
  exact le_of_eq (by simp only [mul_comm,mul_left_comm,mul_assoc])

theorem patch_floor (hT : 0<T) (hL : 0<L) (hk : 0<κ) (hm : 0<m) (ℓ : ℤ) (j : ℕ) :
    ∃ R>0, ∃ C : ℝ≥0∞,0<C ∧ ∀ ρ∈Ioc (0:ℝ) R, ∀ flip : Bool,
      C ≤ ∫⁻ q in patch T L ρ, ENNReal.ofReal
        (crossedTerm hT L κ m ℓ (exchangeSineProbe L T) flip (critical j) j q) ∂crossLaw hT L := by
  obtain ⟨r₁,p₁,c,hc,mass⟩ := patch_mass hT hL
  obtain ⟨r₂,p₂,a,ha,cost⟩ := point_floor hT hL hk hm ℓ j
  refine ⟨min (small T) (min r₁ r₂),lt_min (small_pos hT) (lt_min p₁ p₂),
    ENNReal.ofReal a*c,ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha).ne' hc.ne',?_⟩
  intro ρ p flip
  have h := p.2.trans (min_le_right ..)
  have b := mass ρ ⟨p.1,h.trans (min_le_left ..)⟩
  have w := windowVol_pos p.1
  have e : ENNReal.ofReal a*c = ENNReal.ofReal (a/windowVol ρ)*(c*ENNReal.ofReal (windowVol ρ)) := by
    rw [mul_left_comm,←ENNReal.ofReal_mul (div_nonneg ha.le w.le),div_mul_cancel₀ _ w.ne',mul_comm]
  rw [e]
  refine (mul_le_mul_left' b _).trans ?_
  refine le_trans (b:=∫⁻ _ in patch T L ρ, ENNReal.ofReal (a/windowVol ρ) ∂crossLaw hT L)
    (by simp) (setLIntegral_mono' (patch_meas T hL p.1) ?_)
  intro q hq
  obtain ⟨good,span',tube⟩ := patch_span hT ⟨p.1,p.2.trans (min_le_left ..)⟩ hq
  obtain ⟨y,hy,ey⟩ := hq.2.2.2.2
  have lb := cost ρ ⟨p.1,h.trans (min_le_right ..)⟩ q good hq.2.2.1 hq.2.2.2.1
    ⟨y,hy,ey.symm⟩ span' tube flip
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ w).mpr (lb.trans_eq (mul_comm ..)))

end UV.BandExchange

end

/-! Disjoint physical depth bands force logarithmic divergence on the zero-winding chart. The critical moment is 55 + 2j. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped Function
attribute [local instance] Real.fact_zero_lt_one
variable {L R : ℝ}

def radius (R : ℝ) (k : ℕ) := R*(1/2:ℝ)^k
def slices (T L R : ℝ) (k : ℕ) := patch T L (radius R k)
def contractible (T : ℝ) := {q : Cross T | wind q=0}
def truncated (T R : ℝ) (n : ℕ) :=
  {q : Cross T | wind q=0 ∧ radius R n < (path q).val (beginAt q)}

theorem radius_mem (hR : 0<R) (k : ℕ) : radius R k ∈ Ioc (0:ℝ) R :=
  ⟨mul_pos hR (by positivity),mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem smaller (hR : 0<R) {k l : ℕ} (h : k<l) : 3*radius R l/2≤radius R k := by
  have e : radius R l ≤ radius R (k+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hR.le
  rw [show radius R (k+1)=radius R k/2 by unfold radius; rw [pow_succ]; ring] at e
  linarith only [e,(radius_mem hR k).1]

theorem slices_disjoint (T L : ℝ) (hR : 0<R) : Pairwise (Disjoint on slices T L R) := by
  have sep {k l : ℕ} (h : k<l) : Disjoint (slices T L R k) (slices T L R l) := by
    apply Set.disjoint_left.mpr
    intro q h₁ h₂
    exact not_lt_of_ge (h₂.1.2.1.1.2.trans (smaller hR h)) h₁.1.2.1.1.1
  intro i j h
  exact (lt_or_gt_of_ne h).elim (fun e => sep e) (fun e => (sep e).symm)

theorem shells {μ : Measure (Cross T)} {f : Cross T → ℝ≥0∞} {c : ℝ≥0∞}
    (hL : 0<L) (hR : 0<R) (hc : 0<c)
    (floor : ∀ k, c ≤ ∫⁻ q in slices T L R k,f q ∂μ) :
    (∀ n : ℕ, n • c ≤ ∫⁻ q in truncated T R n,f q ∂μ) ∧
    (∫⁻ q in contractible T,f q ∂μ)=⊤ ∧ (∫⁻ q,f q ∂μ)=⊤ := by
  have ms (k : ℕ) : MeasurableSet (slices T L R k) := patch_meas T hL (radius_mem hR k).1
  have d := slices_disjoint T L hR
  have all : (∫⁻ q in contractible T, f q ∂μ)=⊤ := by
    have sub : (⋃ k,slices T L R k) ⊆ contractible T := by
      intro q h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact hk.2.2.1
    apply top_unique
    apply le_trans _ (lintegral_mono_set sub)
    rw [lintegral_iUnion ms d]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) hc.ne').symm.le.trans (ENNReal.tsum_le_tsum floor)
  refine ⟨?_,all,top_unique (all.symm.le.trans (setLIntegral_le_lintegral _ _))⟩
  intro n
  have sub : (⋃ k∈Finset.range n,slices T L R k) ⊆ truncated T R n := by
    intro q h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨i,hq⟩ := mem_iUnion.mp hk
    have a : radius R n ≤ radius R k := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_range.mp i).le) hR.le
    exact ⟨hq.2.2.1,a.trans_lt hq.1.2.1.1.1⟩
  apply le_trans _ (lintegral_mono_set sub)
  have pd : Set.PairwiseDisjoint (↑(Finset.range n)) (slices T L R) :=
    fun _ _ _ _ neq => d neq
  rw [lintegral_biUnion_finset pd (fun i _ => ms i)]
  simpa only [Finset.sum_const,Finset.card_range] using Finset.sum_le_sum
    (s:=Finset.range n) (fun i _ => floor i)

def marked (hT : 0<T) (L κ m : ℝ) (ℓ : ℤ) (j : ℕ) (flip : Bool) (q : Cross T) :=
  ENNReal.ofReal (crossedTerm hT L κ m ℓ (exchangeSineProbe L T) flip (critical j) j q)

theorem crossed_diverges (hT : 0<T) (hL : 0<L) (hk : 0<κ) (hm : 0<m) (ℓ : ℤ) (j : ℕ) :
    ∃ R>0, ∃ c : ℝ≥0∞,0<c ∧ ∀ flip : Bool,
      (∀ n : ℕ, n • c ≤ ∫⁻ q in truncated T R n,marked hT L κ m ℓ j flip q ∂crossLaw hT L) ∧
      (∫⁻ q in contractible T,marked hT L κ m ℓ j flip q ∂crossLaw hT L)=⊤ ∧
      (∫⁻ q,marked hT L κ m ℓ j flip q ∂crossLaw hT L)=⊤ := by
  obtain ⟨R,hR,c,hc,b⟩ := patch_floor hT hL hk hm ℓ j
  exact ⟨R,hR,c,hc,fun flip => shells hL hR hc (fun k => b _ (radius_mem hR k) flip)⟩

end UV.BandExchange

end

/-! The complete two-hop law, the shared-path direct histories and the two distinguishable exchanges. -/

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

structure Model where
  T : ℝ
  L : ℝ
  κ : ℝ
  m : ℝ
  ℓ : ℤ
  ht : 0<T
  hL : 0<L
  hk : 0<κ
  hm : 0<m
  hl : ℓ≠0

variable (M : Model)

def pitch := 2*π/M.L
theorem pitch_pos : 0<pitch M := div_pos (by positivity) M.hL
theorem cell_size : 2*π/pitch M=M.L := by
  have p := M.hL
  unfold pitch
  field_simp

variable (B : SlabProbe M.T)
def single : ChartLaw (ReturnHistory M.T) where
  μ := returnLaw M.ht (pitch M) M.κ M.m
  w := switchKill M.ℓ
  y := returnCost (pitch M)
  l := pairRead M.ht (pitch M) B
  mw := switch_kill_meas _
  my := (return_cost_data (pitch_pos M)).1
  ml := pairRead_meas M.ht (pitch M) B
  pw _ := exp_nonneg _
  py := (return_cost_data (pitch_pos M)).2

instance single_sf : SFinite (single M B).μ := by
  haveI := return_finite M.ht (pitch_pos M) M.hk M.hm
  change SFinite (returnLaw M.ht (pitch M) M.κ M.m)
  infer_instance

def retrace (S : Set (Twin M.T)) : ChartLaw (Twin M.T) where
  μ := (twinLaw M.ht (pitch M)).restrict S
  w := dirWeight (pitch M) M.κ M.m M.ℓ
  y := twinCost (pitch M)
  l := twinRead M.ht (pitch M) B
  mw := dirWeight_meas (pitch M) M.κ M.m M.ℓ
  my := twinCost_meas _
  ml := twinRead_meas M.ht (pitch M) B
  pw := dirWeight_nn _ _ _ _
  py := twinCost_nn (pitch_pos M)

def quad (f : Bool) : ChartLaw (Cross M.T) where
  μ := crossLaw M.ht M.L
  w := crossedWeight M.L M.κ M.m M.ℓ f
  y := crossedCost M.L f
  l := crossedProbe M.ht M.L B f
  mw := crossedWeight_meas M.L M.κ M.m M.ℓ f
  my := crossedCost_meas M.L f
  ml := crossedProbe_meas M.ht M.L B f
  pw := crossedWeight_nn _ _ _ _ _
  py := crossedCost_nn M.hL f

theorem single_full : full (single M B) := by
  intro n j
  have h := switched_moments M.ht (pitch_pos M) M.hk M.hm M.hl n (fun _:Fin j => B)
  simp only [switch_mark_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  apply Integrable.congr h
  apply ae_of_all
  intro q
  change switchKill _ q * returnCost _ q ^ n * switchLinear M.ht (pitch M) q B ^ j =
    switchKill _ q * pairRead M.ht (pitch M) B q^j * returnCost _ q^n
  rw [show pairRead M.ht (pitch M) B q = switchLinear M.ht (pitch M) q B from rfl]
  ring

theorem lower_full : full (independent (single M B)) := independent_full _ (single_full M B)

theorem retrace_full (S : Set (Twin M.T)) : full (retrace M B S) := by
  intro n j
  apply Integrable.congr (direct_restrict M.ht (pitch_pos M) M.hk M.hm M.hl B n j S)
  apply ae_of_all
  intro q
  simp only [dirTerm,bare,marksAt,retrace]
  ring

theorem quad_light (f : Bool) : light (quad M B f) := by
  intro j
  have i := crossed_probe_integrable M.ht M.hk M.hm M.hL M.ℓ B f j
  unfold crossedTerm at i
  unfold marksAt
  simpa only [quad,pow_zero,mul_one] using i

def testWave : SlabProbe M.T := exchangeSineProbe M.L M.T

theorem quad_bare (f : Bool) (j : ℕ) (q : Cross M.T) :
    ENNReal.ofReal (bare (quad M (testWave M) f) (critical j) j q)=
      marked M.ht M.L M.κ M.m M.ℓ j f q := by
  unfold marked crossedTerm
  simp only [bare,marksAt,quad,testWave]
  congr 1
  ring

theorem quad_infinite (f : Bool) (j : ℕ) :
    absMass (quad M (testWave M) f) (critical j) j=⊤ := by
  obtain ⟨_,_,_,_,h⟩ := crossed_diverges M.ht M.hL M.hk M.hm M.ℓ j
  unfold absMass
  simp_rw [quad_bare]
  exact (h f).2.2

end UV.BandExchange

end

/-! Sourced position contractions on each ordered chart agree with the integrands differentiated in the fourth logarithm. -/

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
variable (M : Model) (B : SlabProbe M.T)

def legs (L : ℝ) (s : Fin 4→Icc (0:ℝ) M.T) (x z : Fin 4→Spatial) (u : Fin 4→ℝ) :=
  fun i => probeChord L B (s i) (u i) (x i) (z i)

def directTime (q : Twin M.T) (i : Fin 4) := projIcc 0 M.T M.ht.le (timeOrder q i)

theorem direct_probe (q : Twin M.T) :
    ∑ i,legs M B (2*π/pitch M) (directTime M q) (starts q) (lifts (pitch M) q) (atHops q) i =
      twinRead M.ht (pitch M) B q := by
  rw [Fin.sum_univ_four,add_assoc]
  rfl

variable {μ : Measure (Photon→ℝ)}

theorem shared_direct (hμ : common μ) (θ : UnitAddCircle) (e b : ℝ)
    {q : Twin M.T} (h : valid q) :
    let d := pitch M
    let J := rays (pitch_pos M) (show 0<(2*π/pitch M)^3 from
      pow_pos (div_pos (by positivity) (pitch_pos M)) 3)
      (starts q) (lifts d q) (depths_pos q h) (timeOrder q)
    let A := legs M B (2*π/d) (directTime M q) (starts q) (lifts d q) (atHops q)
    wilsonRead μ J M.ℓ θ (dirWeight d M.κ M.m M.ℓ q) (bothGauss d q) e b A =
      entry (retrace M B (orders M.T)) 0 e b q := by
  dsimp only
  rw [four_link hμ,direct_probe]
  simp only [entry,marksAt,pow_zero,mul_one]
  rfl

theorem shared_crossed (hμ : common μ) (θ : UnitAddCircle) (e b : ℝ) (f : Bool)
    {q : Cross M.T} (h : q∈ordered M.T) :
    let u := fun i => (path q).property _ (times_valid h f i)
    let J := rays (pitch_pos M) (pow_pos M.hL 3)
      (startPoint q) (step M.L q) (u:=depth f q) u (crossTime f q)
    let A := legs M B M.L (boundedTime M.ht f q) (startPoint q) (step M.L q) (depth f q)
    wilsonRead μ J M.ℓ θ (crossedWeight M.L M.κ M.m M.ℓ f q) (crossedGauss M.L f q) e b A =
      entry (quad M B f) 0 e b q := by
  dsimp only
  rw [four_link hμ]
  simp only [entry,marksAt,pow_zero,mul_one]
  rfl

theorem direct_heat (q : Twin M.T) (h : valid q) :
    let δ := pitch M
    let u := atHops q
    let τ := timeOrder q
    dirWeight δ M.κ M.m M.ℓ q =
      exp (-(2*M.m*((τ 1-τ 0)+(τ 3-τ 2)))) * exp (-((M.ℓ:ℝ)^2 * bothAng q)) *
        (sqrt (u 0))^3 * (sqrt (u 2))^3 *
          (∏ i,twoBandDisplacementDensity (sqrt (M.κ*u i)) (lifts δ q i)) := by
  intro δ u τ
  rw [dirWeight,return_weight_lifts M.hk δ M.m (left q) (depths_pos q h 0),
    return_weight_lifts M.hk δ M.m (right q) (depths_pos q h 2),
    Fin.prod_univ_four,mul_add (2*M.m),neg_add,Real.exp_add]
  simp only [u,τ,atHops,timeOrder,lifts,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ]
  ring

end UV.BandExchange

end

/-! Fermion signs and the normalized g⁴ log coefficient. The subtraction uses two independent radial paths, whereas the direct term uses just one. -/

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
variable (M : Model) (B : SlabProbe M.T)

def secondHop (e b : ℝ) := sourced (single M B) 0 e b
def fourthHop (e b : ℝ) := sourced (retrace M B (orders M.T)) 0 e b -
  (sourced (quad M B false) 0 e b + sourced (quad M B true) 0 e b)

def logJet (j : ℕ) (e b : ℝ) :=
  sourced (retrace M B (orders M.T)) j e b -
    (sourced (quad M B false) j e b+sourced (quad M B true) j e b) -
    (1/2:ℂ) * sourced (independent (single M B)) j e b

def connected (e b : ℝ) := logJet M B 0 e b - logJet M B 0 e 0

theorem second_law (e b : ℝ) :
    secondHop M B e b=switchVacuum M.ht (pitch M) M.κ M.m M.ℓ e (b • B) := by
  unfold secondHop sourced switchVacuum switchResponse
  apply integral_congr_ae
  apply ae_of_all
  intro q
  have h : (single M B).l q=switchLinear M.ht (pitch M) q B := rfl
  simp only [switchEntry,switch_mark_prod,Finset.univ_eq_empty,Finset.prod_empty,map_smul,
    smul_eq_mul,entry,marksAt,pow_zero,mul_one,h]
  rfl

theorem split_direct (e b : ℝ) :
    let D := fun S => sourced (retrace M B S) 0 e b
    D (orders M.T)=D (apart M.T)+D (same M.T)+D (nested M.T) := by
  intro D
  have hi : Integrable (entry (retrace M B univ) 0 e b) (twinLaw M.ht (pitch M)) := by
    have i := entry_int _ (full_light _ (retrace_full M B univ)) 0 e b
    change Integrable _ ((twinLaw M.ht (pitch M)).restrict univ) at i
    rw [Measure.restrict_univ] at i
    exact i
  exact disjoint_orders M.ht (pitch M) hi

def orderPair (D : Set (Twin M.T) → ℂ) (Q : Bool → ℂ) (p h : Bool) :=
  if p=h then D (if p then nested M.T else same M.T) else Q p

theorem fourth_law (e b : ℝ) :
    let D := fun S => sourced (retrace M B S) 0 e b
    let Q := fun f => sourced (quad M B f) 0 e b
    fourthHop M B e b = D (apart M.T) +
      ∑ p : Bool,∑ h : Bool,sign p h * orderPair M D Q p h := by
  intro D Q
  have ds := split_direct M B e b
  change D (orders M.T)=_ at ds
  change D (orders M.T)-(Q false+Q true)=_
  rw [ds]
  simp [Fintype.sum_bool,sign,orderPair,D,Q]
  ring

theorem log_fourth (e b : ℝ) :
    logJet M B 0 e b = fourthHop M B e b - secondHop M B e b ^ 2 / 2 := by
  unfold logJet fourthHop secondHop
  rw [independent_square]
  ring

theorem bare_log_equations (e b : ℝ) :
    let A := secondHop M B e b
    let F := fourthHop M B e b
    let K := logJet M B 0 e b
    (∀ c : ℂ, 4*c+A*(2*A)=4*F ↔ c=K) ∧
      K+A^2/2=F ∧ connected M B e b =
        (F-A^2/2)-(fourthHop M B e 0-secondHop M B e 0^2/2) := by
  dsimp only [connected]
  rw [log_fourth,log_fourth]
  refine ⟨fun c => ⟨fun h => ?_,fun h => ?_⟩,by ring,rfl⟩
  · linear_combination h/4
  · linear_combination 4*h

end UV.BandExchange

end

/-! Assemble the ordered Wilson expectation with the two independent species signs before extracting a coefficient. -/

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
attribute [local instance] Real.fact_zero_lt_one
variable (M : Model) (B : SlabProbe M.T) (μ : Measure (Photon→ℝ))
  (θ : UnitAddCircle) (e b : ℝ)

def unpaired (q : Twin M.T) : ℂ :=
  if h : valid q then
    let d := pitch M
    let J := rays (pitch_pos M) (show 0<(2*π/pitch M)^3 from
      pow_pos (div_pos (by positivity) (pitch_pos M)) 3)
      (starts q) (lifts d q) (depths_pos q h) (timeOrder q)
    let A := legs M B (2*π/d) (directTime M q) (starts q) (lifts d q) (atHops q)
    wilsonRead μ J M.ℓ θ (dirWeight d M.κ M.m M.ℓ q) (bothGauss d q) e b A
  else 0

def exchanged (f : Bool) (q : Cross M.T) : ℂ :=
  if h : q∈ordered M.T then
    let u := fun i => (path q).property _ (times_valid h f i)
    let J := rays (pitch_pos M) (pow_pos M.hL 3)
      (startPoint q) (step M.L q) (u:=depth f q) u (crossTime f q)
    let A := legs M B M.L (boundedTime M.ht f q) (startPoint q) (step M.L q) (depth f q)
    wilsonRead μ J M.ℓ θ (crossedWeight M.L M.κ M.m M.ℓ f q) (crossedGauss M.L f q) e b A
  else 0

def wilsonD (S : Set (Twin M.T)) :=
  ∫ q in S,unpaired M B μ θ e b q ∂twinLaw M.ht (pitch M)
def wilsonQ (f : Bool) :=
  ∫ q,exchanged M B μ θ e b f q ∂crossLaw M.ht M.L

def fourHopPath :=
  wilsonD M B μ θ e b (apart M.T) +
    ∑ p : Bool,∑ h : Bool,sign p h * orderPair M (wilsonD M B μ θ e b) (wilsonQ M B μ θ e b) p h

theorem direct_path (hμ : common μ) (S : Set (Twin M.T)) :
    IntegrableOn (unpaired M B μ θ e b) S (twinLaw M.ht (pitch M)) ∧
    wilsonD M B μ θ e b S=sourced (retrace M B S) 0 e b := by
  have eq : unpaired M B μ θ e b =ᵐ[(twinLaw M.ht (pitch M)).restrict S]
      entry (retrace M B S) 0 e b := by
    filter_upwards [ae_restrict_of_ae (twin_valid M.ht (pitch M))] with q h
    rw [unpaired,dif_pos h]
    exact shared_direct M B hμ θ e b h
  exact ⟨(entry_int _ (full_light _ (retrace_full M B S)) 0 e b).congr eq.symm,
    integral_congr_ae eq⟩

theorem exchange_path (hμ : common μ) (f : Bool) :
    Integrable (exchanged M B μ θ e b f) (crossLaw M.ht M.L) ∧
    wilsonQ M B μ θ e b f=sourced (quad M B f) 0 e b := by
  have eq : exchanged M B μ θ e b f =ᵐ[crossLaw M.ht M.L] entry (quad M B f) 0 e b := by
    filter_upwards [ae_restrict_mem (μ:=fullLaw M.ht M.L) (ordered_meas M.T)] with q h
    rw [exchanged,dif_pos h]
    exact shared_crossed M B hμ θ e b f h
  exact ⟨(entry_int _ (quad_light M B f) 0 e b).congr eq.symm,integral_congr_ae eq⟩

theorem path_value (hμ : common μ) :
    fourHopPath M B μ θ e b=fourthHop M B e b := by
  have d : wilsonD M B μ θ e b = fun S => sourced (retrace M B S) 0 e b :=
    funext fun S => (direct_path M B μ θ e b hμ S).2
  have k : wilsonQ M B μ θ e b = fun f => sourced (quad M B f) 0 e b :=
    funext fun f => (exchange_path M B μ θ e b hμ f).2
  rw [fourHopPath,d,k]
  exact (fourth_law M B e b).symm

end UV.BandExchange

end

/-! One-sided finite Taylor data in the electric variable x = e². Each successive quotient has a continuous extension on the right at the origin. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

/-- A recursive Peano expansion. The last coefficient is the right limit of the
last quotient, so no derivatives away from zero are required. -/
def Peano : ℕ → (ℝ→ℝ) → Prop
  | 0,F => Tendsto F (𝓝[>] 0) (𝓝 (F 0))
  | n+1,F => ∃ G,Peano n G ∧ ∀ x,0≤x → F x=F 0+x*G x

variable {F G : ℝ→ℝ}

theorem peano_right {n : ℕ} (h : Peano n F) : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
  induction n generalizing F with
  | zero => exact h
  | succ n ih =>
    obtain ⟨G,t,p⟩ := h
    have a : Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have s : Tendsto (fun x => F 0+x*G x) (𝓝[>] 0) (𝓝 (F 0)) := by
      simpa using (a.mul (ih t)).const_add (F 0)
    apply s.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (p x (show 0<x from hx).le).symm

theorem peano_neg {n : ℕ} (h : Peano n F) : Peano n (fun x => -F x) := by
  induction n generalizing F with
  | zero => exact (peano_right h).neg
  | succ n ih =>
    obtain ⟨G,t,p⟩ := h
    refine ⟨_,ih t,fun x hx => ?_⟩
    change -F x= -F 0+x*(-G x)
    rw [p x hx]
    ring

theorem fd_product (p : ∀ x,0≤x → F x=F 0+x*G x) {a : ℝ} (ha : 0<a)
    (n k : ℕ) :
    fd a F (n+1) (k*a) =
      (k:ℝ)*fd a G n (k*a) - ((k:ℝ)+n+1)*fd a G n ((k+1:ℝ)*a) := by
  induction n generalizing k with
  | zero =>
    simp only [fd,Nat.cast_zero,add_zero]
    rw [p (k*a) (by positivity),p (k*a+a) (by positivity),add_mul (k:ℝ) 1,one_mul]
    field_simp
    ring
  | succ n ih =>
    change (fd a F (n+1) (k*a)-fd a F (n+1) (k*a+a))/a=
      (k:ℝ)*fd a G (n+1) (k*a) - ((k:ℝ)+((n+1:ℕ):ℝ)+1)*fd a G (n+1) ((k+1:ℝ)*a)
    rw [show (k:ℝ)*a+a=((k+1:ℕ):ℝ)*a by push_cast;ring,ih,ih]
    push_cast
    simp only [fd,add_mul,one_mul]
    ring

theorem peano_fd {n : ℕ} (h : Peano n F) (k : ℕ) :
    ∃ y : ℝ, Tendsto (fun a => fd a F n (k*a)) (𝓝[>] 0) (𝓝 y) := by
  induction n generalizing F k with
  | zero =>
    refine ⟨F 0,?_⟩
    cases k with
    | zero => simp [fd]
    | succ k =>
      have t : Tendsto (fun a : ℝ => ((k+1:ℕ):ℝ)*a) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · have c : Continuous (fun a : ℝ => ((k+1:ℕ):ℝ)*a) := by fun_prop
          simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
        · filter_upwards [self_mem_nhdsWithin] with a ha
          exact mul_pos (by positivity) (show 0<a from ha)
      exact (peano_right h).comp t
  | succ n ih =>
    obtain ⟨G,t,p⟩ := h
    obtain ⟨u,hu⟩ := ih t k
    obtain ⟨v,hv⟩ := ih t (k+1)
    refine ⟨_,((hu.const_mul (k:ℝ)).sub (hv.const_mul ((k:ℝ)+n+1))).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [fd_product p (show 0<a from ha)]
    push_cast; rfl

theorem no_jet {n : ℕ} (bad : Tendsto (fun a=>fd a F n 0) (𝓝[>] 0) atBot) :
    ¬Peano n F := by
  intro h
  obtain ⟨x,t⟩ := peano_fd h 0
  simp only [Nat.cast_zero,zero_mul] at t
  obtain ⟨a,p,q⟩ := ((t.eventually (lt_mem_nhds (show x-1<x by linarith))).and
    (bad.eventually (eventually_le_atBot (x-1)))).exists
  exact (not_lt_of_ge q) p

theorem fd_congr (p : ∀ x,0≤x → F x=G x) {a : ℝ} (ha : 0<a)
    (n : ℕ) {x : ℝ} (hx : 0≤x) : fd a F n x=fd a G n x := by
  induction n generalizing x with
  | zero => exact p x hx
  | succ n ih => simp only [fd,ih hx,ih (add_nonneg hx ha.le)]

theorem prefactor {n : ℕ} (p : ∀ x,0≤x → F x= -(x*G x))
    (c : Tendsto G (𝓝[>] 0) (𝓝 (G 0)))
    (bad : Tendsto (fun a=>fd a G n 0) (𝓝[>] 0) atBot) :
    ¬Peano (n+1) F := by
  intro h
  obtain ⟨H,k,e⟩ := peano_neg h
  have z : F 0=0 := by simpa using p 0 le_rfl
  have m (x : ℝ) (hx : 0<x) : H x=G x := by
    have u : -F x = -F 0+x*H x := e x hx.le
    rw [z,p x hx.le,neg_neg,neg_zero,zero_add] at u
    exact mul_left_cancel₀ hx.ne' u.symm
  have t : H 0=G 0 := tendsto_nhds_unique
    ((peano_right k).congr' (show H =ᶠ[𝓝[>] 0] G from
      eventually_of_mem self_mem_nhdsWithin fun x hx => m x hx)) c
  refine no_jet (F:=H) (n:=n) (bad.congr' ?_) k
  filter_upwards [self_mem_nhdsWithin] with a ha
  apply Eq.symm
  refine fd_congr (F:=H) (G:=G) ?_ (show 0<a from ha) n le_rfl
  intro x hx
  rcases hx.eq_or_lt with rfl|u
  · exact t
  · exact m x u

end UV.BandExchange

end

/-! Only the unmarked cost mass is needed for right continuity. The argument permits infinite higher moments. -/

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

theorem jet_right (h : light P) (j : ℕ) :
    Tendsto (realJet P j) (𝓝[>] 0) (𝓝 (realJet P j 0)) := by
  let w := marksAt P j
  have b : ∀ᶠ x : ℝ in 𝓝[>] 0,0<x := self_mem_nhdsWithin
  unfold realJet lap
  apply tendsto_integral_filter_of_dominated_convergence (fun q=>‖w q‖)
  · exact .of_forall fun x => ((mark_meas P j).mul
      ((measurable_const.mul P.my).neg.exp)).aestronglyMeasurable
  · filter_upwards [b] with x hx
    apply ae_of_all
    intro q
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hx.le (P.py _))))
  · exact (h j).norm
  · apply ae_of_all
    intro q
    have c : Continuous (fun x : ℝ => marksAt P j q * exp (-(x*P.y q))) := by fun_prop
    exact (c.tendsto 0).mono_left nhdsWithin_le_nhds

end UV.BandExchange

end

/-! The real functions of a=e² which remain after removing precisely the factors (i e)^j from the two source derivatives. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable (M : Model) (B : SlabProbe M.T)

def stripped (j : ℕ) (x : ℝ) : ℝ :=
  realJet (retrace M B (orders M.T)) j x -
    (realJet (quad M B false) j x+realJet (quad M B true) j x) -
    (1/2:ℝ)*realJet (independent (single M B)) j x

theorem strip_zero (j : ℕ) (e : ℝ) : logJet M B j e 0=(stripped M B j (e^2):ℂ) := by
  simp [logJet,stripped,at_zero]

theorem log_insertion (j : ℕ) (e b : ℝ) :
    HasDerivAt (logJet M B j e) (Complex.I*e*logJet M B (j+1) e b) b := by
  have d := insertion _ (full_light _ (retrace_full M B (orders M.T))) j e b
  have x (f : Bool) := insertion _ (quad_light M B f) j e b
  have p := insertion _ (full_light _ (lower_full M B)) j e b
  convert (d.sub ((x false).add (x true))).sub (p.const_mul (1/2:ℂ)) using 1
  unfold logJet
  ring

theorem first_source (e b : ℝ) :
    HasDerivAt (connected M B e) (Complex.I*e*logJet M B 1 e b) b :=
  (log_insertion M B 0 e b).sub_const _

theorem second_source (e b : ℝ) :
    HasDerivAt (deriv (connected M B e)) (-(e:ℂ)^2*logJet M B 2 e b) b := by
  rw [show deriv (connected M B e) = fun u => Complex.I*e*logJet M B 1 e u from
    funext fun u => (first_source M B e u).deriv]
  convert (log_insertion M B 1 e b).const_mul (Complex.I*e) using 1
  rw [←mul_assoc,←sq,mul_pow,Complex.I_sq]
  ring

theorem response_coefficients (e : ℝ) :
    fourthHop M B e 0-secondHop M B e 0^2/2 = (stripped M B 0 (e^2):ℂ) ∧
    deriv (deriv (connected M B e)) 0 = -(e:ℂ)^2*(stripped M B 2 (e^2):ℂ) := by
  rw [←log_fourth,(second_source M B e 0).deriv,strip_zero,strip_zero]
  exact ⟨rfl,rfl⟩

end UV.BandExchange

end

/-! The real subtracted fourth log has unbounded signed differences at both critical orders. This argument does not subtract two divergent integrals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable (M : Model) (B : SlabProbe M.T)

theorem direct_limit (n j : ℕ) :
    let D := retrace M B (orders M.T)
    Tendsto (fun a => fd a (realJet D j) n 0) (𝓝[>] 0) (𝓝 (mass D n j)) :=
  regular _ (retrace_full M B _) n j

theorem disconnected_limit (n j : ℕ) :
    let P := independent (single M B)
    Tendsto (fun a => fd a (realJet P j) n 0) (𝓝[>] 0) (𝓝 (mass P n j)) :=
  regular _ (lower_full M B) n j

theorem crossed_limit (f : Bool) {j : ℕ} (hj : Even j) :
    Tendsto (fun a => fd a (realJet (quad M (testWave M) f) j) (critical j) 0) (𝓝[>] 0) atTop :=
  divergent _ (quad_light M _ f) _ hj (quad_infinite M f j)

theorem normalized_limit {j : ℕ} (hj : Even j) :
    Tendsto (fun a => fd a (stripped M (testWave M) j) (critical j) 0) (𝓝[>] 0) atBot := by
  let B := testWave M
  let n := critical j
  let D := retrace M B (orders M.T)
  let S := independent (single M B)
  let A := mass D n j
  let C := mass S n j
  have d : Tendsto (fun a => fd a (realJet D j) n 0) (𝓝[>] 0) (𝓝 A) := direct_limit M B n j
  have p : Tendsto (fun a => fd a (realJet S j) n 0) (𝓝[>] 0) (𝓝 C) := disconnected_limit M B n j
  apply tendsto_atBot.mpr
  intro r
  filter_upwards [d.eventually (gt_mem_nhds (show A<A+1 by linarith)),
    p.eventually (lt_mem_nhds (show C-1<C by linarith)),
    (crossed_limit M false hj).eventually (eventually_ge_atTop (A+2-C/2-r)),
    (crossed_limit M true hj).eventually (eventually_ge_atTop 0)] with a hd hp hu hv
  change fd a (realJet D j) n 0 < A+1 at hd
  change C-1 < fd a (realJet S j) n 0 at hp
  unfold stripped
  rw [fd_sub,fd_sub,fd_sum,fd_scale]
  linarith only [hd,hp,hu,hv]

def vacuumDifference (a : ℝ) :=
  -fd a (stripped M (testWave M) 0) 55 0 / (Nat.factorial 55:ℝ)
def responseDifference (a : ℝ) :=
  fd a (stripped M (testWave M) 2) 59 0 / (Nat.factorial 59:ℝ)

theorem vacuum_order : Tendsto (vacuumDifference M) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro b
  have p : 0<(Nat.factorial 55:ℝ) := by positivity
  filter_upwards [(normalized_limit M (show Even (0:ℕ) from ⟨0,rfl⟩)).eventually
    (eventually_le_atBot (-(b*(Nat.factorial 55:ℝ))))] with a h
  apply (le_div_iff₀ p).mpr
  simpa only [neg_neg] using neg_le_neg h

theorem response_order : Tendsto (responseDifference M) (𝓝[>] 0) atBot := by
  apply tendsto_atBot.mpr
  intro b
  have p : 0<(Nat.factorial 59:ℝ) := by positivity
  filter_upwards [(normalized_limit M (show Even (2:ℕ) from ⟨1,rfl⟩)).eventually
    (eventually_le_atBot (b*(Nat.factorial 59:ℝ)))] with a h
  exact (div_le_iff₀ p).mpr h

end UV.BandExchange

end

/-! Bare fourth logarithm of the signed Wilson expectation. Restore the factor −e² before testing the response for finite Taylor data. -/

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
variable (M : Model) (B : SlabProbe M.T) (μ : Measure (Photon→ℝ))
  (θ : UnitAddCircle)

def pathLog (e b : ℝ) : ℂ :=
  fourHopPath M B μ θ e b -
    switchVacuum M.ht (pitch M) M.κ M.m M.ℓ e (b • B)^2/2

def sourceLog (e b : ℝ) : ℂ :=
  pathLog M B μ θ e b - pathLog M B μ θ e 0

def vacuum (x : ℝ) := (pathLog M (testWave M) μ θ (sqrt x) 0).re
def response (x : ℝ) := (deriv (deriv (sourceLog M (testWave M) μ θ (sqrt x))) 0).re

theorem path_log (hμ : common μ) (e b : ℝ) :
    pathLog M B μ θ e b=logJet M B 0 e b := by
  rw [pathLog,path_value M B μ θ e b hμ,←second_law M B e b,log_fourth]

theorem source_log (hμ : common μ) (e : ℝ) :
    sourceLog M B μ θ e=connected M B e := by
  funext b
  rw [sourceLog,path_log M B μ θ hμ,path_log M B μ θ hμ,connected]

theorem vacuum_value (hμ : common μ) (x : ℝ) (p : 0≤x) :
    vacuum M μ θ x=stripped M (testWave M) 0 x := by
  rw [vacuum,path_log M _ μ θ hμ,strip_zero,sq_sqrt p,Complex.ofReal_re]

theorem response_value (hμ : common μ) (x : ℝ) (p : 0≤x) :
    response M μ θ x= -(x*stripped M (testWave M) 2 x) := by
  rw [response,source_log M _ μ θ hμ,(response_coefficients M _ _).2,
    ←Complex.ofReal_pow,sq_sqrt p,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.ofReal_re,neg_mul]

theorem strip_right (j : ℕ) : Tendsto (stripped M B j) (𝓝[>] 0) (𝓝 (stripped M B j 0)) :=
  ((jet_right _ (full_light _ (retrace_full M B (orders M.T))) j).sub
    ((jet_right _ (quad_light M B false) j).add (jet_right _ (quad_light M B true) j))).sub
      ((jet_right _ (full_light _ (lower_full M B)) j).const_mul (1/2:ℝ))

theorem vacuum_jet (hμ : common μ) : ¬Peano 55 (vacuum M μ θ) := by
  refine no_jet ((normalized_limit M (show Even (0:ℕ) from ⟨0,rfl⟩)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (fd_congr (vacuum_value M μ θ hμ) (show 0<a from ha) 55 le_rfl).symm

theorem response_jet (hμ : common μ) : ¬Peano 60 (response M μ θ) :=
  prefactor (n:=59) (response_value M μ θ hμ) (strip_right M (testWave M) 2)
    (normalized_limit M (show Even (2:ℕ) from ⟨1,rfl⟩))

end UV.BandExchange

end

/-! A two-sided Taylor jet in e would induce a right jet of its symmetric part at x=e². This also tests the true response before its source prefactor is removed. -/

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

def twoSided : ℕ → (ℝ→ℝ) → Prop
  | 0,F => ContinuousAt F 0
  | n+1,F => ∃ G,twoSided n G ∧ ∀ e,F e=F 0+e*G e

def symmetrize (F : ℝ→ℝ) (x : ℝ) :=
  (F (sqrt x)+F (-sqrt x))/2

theorem even_jet {F : ℝ→ℝ} {n : ℕ} (h : twoSided (2*n) F) : Peano n (symmetrize F) := by
  induction n generalizing F with
  | zero =>
    have c : ContinuousAt F 0 := h
    have a : ContinuousAt (symmetrize F) 0 := by
      have p : ContinuousAt F (sqrt 0) := by rwa [sqrt_zero]
      have q : ContinuousAt F (-sqrt 0) := by rwa [sqrt_zero,neg_zero]
      exact ((p.comp continuous_sqrt.continuousAt).add
        (q.comp continuous_sqrt.neg.continuousAt)).div_const _
    exact a.continuousWithinAt
  | succ n ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨G,⟨H,t,q⟩,p⟩ := h
    refine ⟨_,ih t,fun x hx=>?_⟩
    unfold symmetrize
    rw [sqrt_zero,neg_zero,p (sqrt x),p (-sqrt x),q (sqrt x),q (-sqrt x)]
    linear_combination (H (sqrt x)/2+H (-sqrt x)/2) * Real.sq_sqrt hx

variable (M : Model) (μ : Measure (Photon→ℝ)) (θ : UnitAddCircle)

def electricVac (e : ℝ) := (pathLog M (testWave M) μ θ e 0).re
def electricResponse (e : ℝ) :=
  (deriv (deriv (sourceLog M (testWave M) μ θ e)) 0).re

theorem even_vacuum (hμ : common μ) :
    symmetrize (electricVac M μ θ)=vacuum M μ θ := by
  funext x
  unfold symmetrize electricVac vacuum
  rw [path_log M _ μ θ hμ,path_log M _ μ θ hμ,strip_zero,strip_zero,neg_sq]
  ring

theorem even_response (hμ : common μ) :
    symmetrize (electricResponse M μ θ)=response M μ θ := by
  funext x
  unfold symmetrize electricResponse response
  rw [source_log M _ μ θ hμ,source_log M _ μ θ hμ,
    (response_coefficients M _ _).2,(response_coefficients M _ _).2,neg_sq,
    Complex.ofReal_neg,neg_sq]
  ring

theorem charge_obstruction (hμ : common μ) :
    ¬twoSided 110 (electricVac M μ θ) ∧ ¬twoSided 120 (electricResponse M μ θ) := by
  constructor
  · intro h
    have t := even_jet (n:=55) h
    rw [even_vacuum M μ θ hμ] at t
    exact vacuum_jet M μ θ hμ t
  · intro h
    have t := even_jet (n:=60) h
    rw [even_response M μ θ hμ] at t
    exact response_jet M μ θ hμ t

end UV.BandExchange

end

/-! Disjoint time blocks of a vacuum word. The middle charge is zero for an alternating word and twice the elementary charge for either simultaneous-pair contraction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def block (p : RadialHistory T) (a b : ℝ) (k : ℤ) :=
  exp (-((k:ℝ)^2 * switchAction a b p))

def blocks (p : RadialHistory T) (a b c d : ℝ) (ℓ j : ℤ) :=
  block p a b ℓ * block p b c j * block p c d ℓ

def level (a b c d v : ℝ) : ℝ :=
  if v∈Ioc a d then (if v∈Ioc b c then 2 else 1) else 0

def paid (p : RadialHistory T) (a b : ℝ) := (Ioc a b).indicator (clock p)

theorem paid_int (p : RadialHistory T) (a b : ℝ) :
    Integrable (paid p a b) (slab T) := (clock_int p).indicator measurableSet_Ioc

theorem paid_value (p : RadialHistory T) {a b : ℝ} (ha : 0≤a) (hb : b≤T) :
    (∫ v,paid p a b v ∂slab T)=switchAction a b p := by
  have incl : Ioc a b ⊆ Ioc (0:ℝ) T :=
    fun _ h => ⟨ha.trans_lt h.1,h.2.trans hb⟩
  rw [paid,integral_indicator measurableSet_Ioc,slab,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr incl]
  rfl

theorem append_action (p : RadialHistory T) {a b c : ℝ}
    (ha : 0≤a) (hab : a<b) (hbc : b<c) (hc : c≤T) :
    switchAction a b p+switchAction b c p=switchAction a c p := by
  rw [←paid_value p ha (hbc.le.trans hc),←paid_value p (ha.trans hab.le) hc,
    ←paid_value p ha hc,←integral_add (paid_int ..) (paid_int ..)]
  apply integral_congr_ae
  filter_upwards with v
  rcases le_or_gt v b with h|h
  · simp [paid,indicator,mem_Ioc,h,h.trans hbc.le,not_lt.mpr h]
  · simp [paid,indicator,mem_Ioc,h,hab.trans h,not_le.mpr h]

theorem simultaneous (p : RadialHistory T) (ℓ : ℤ) {a b c d : ℝ}
    (ha : 0≤a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d≤T) :
    exp (-((ℓ:ℝ)^2 * ang p (level a b c d)))=blocks p a b c d ℓ (ℓ+ℓ) := by
  have eq : ang p (level a b c d) =
      switchAction a d p+3*switchAction b c p := by
    rw [←paid_value p ha hd,←paid_value p (ha.trans hab.le) (hcd.le.trans hd),
      ←integral_const_mul,←integral_add (paid_int ..) ((paid_int ..).const_mul 3)]
    apply integral_congr_ae
    filter_upwards with v
    by_cases h : v∈Ioc b c
    · have h' : v∈Ioc a d := ⟨hab.trans h.1,h.2.trans hcd.le⟩
      simp [level,paid,h,h'] <;> ring
    · by_cases e : v∈Ioc a d <;> simp [level,paid,h,e]
  rw [eq,←append_action p ha hab (hbc.trans hcd) hd,
    ←append_action p (ha.trans hab.le) hbc hcd hd,blocks,block,block,block,
    ←exp_add,←exp_add]
  push_cast
  ring_nf

def alternating (a b c d v : ℝ) :=
  (Ioc a b).indicator (fun _=> (1:ℝ)) v + (Ioc c d).indicator (fun _=> (1:ℝ)) v

theorem alternating_action (p : RadialHistory T) (ℓ : ℤ) {a b c d : ℝ}
    (ha : 0≤a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d≤T) :
    exp (-((ℓ:ℝ)^2 * ang p (alternating a b c d)))=blocks p a b c d ℓ 0 := by
  have eq : ang p (alternating a b c d)=switchAction a b p+switchAction c d p := by
    have ev (v : ℝ) : alternating a b c d v ^2 * clock p v =
        paid p a b v+paid p c d v := by
      by_cases h : v∈Ioc a b
      · have e : v∉Ioc c d := fun k => (not_le_of_gt (hbc.trans k.1)) h.2
        simp [alternating,paid,h,e]
      · by_cases u : v∈Ioc c d <;> simp [alternating,paid,h,u]
    unfold ang
    simp_rw [ev]
    rw [integral_add (paid_int ..) (paid_int ..)]
    rw [paid_value _ ha ((hbc.trans hcd).le.trans hd),paid_value _ (ha.trans (hab.trans hbc).le) hd]
  rw [eq,blocks,block,block,block,←exp_add,←exp_add]
  push_cast
  ring_nf

end UV.BandExchange

end

/-! Read the three successive angular multipliers directly from each occupied-site history. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

theorem two_orders {a b c d : ℝ} (hab : a<b) (hbc : b<c) (hcd : c<d) :
    alternating a c b d = level a b c d ∧ alternating a d b c = level a b c d := by
  suffices h : ∀ v,alternating a c b d v = level a b c d v ∧
      alternating a d b c v = level a b c d v from
    ⟨funext fun v=>(h v).1,funext fun v=>(h v).2⟩
  intro v
  by_cases h : v≤a
  · have u := h.trans hab.le
    simp [alternating,level,indicator,mem_Ioc,not_lt.mpr h,not_lt.mpr u]
  have x := lt_of_not_ge h
  by_cases k : v≤b
  · have y := k.trans hbc.le
    simp [alternating,level,indicator,mem_Ioc,x,y,y.trans hcd.le,not_lt.mpr k]
  have y := lt_of_not_ge k
  by_cases u : v≤c
  · norm_num [alternating,level,indicator,mem_Ioc,x,y,u,u.trans hcd.le]
  · by_cases w : v≤d <;> simp [alternating,level,indicator,mem_Ioc,x,y,u,w]

def twinAngle (q : Twin T) (ℓ : ℤ) := exp (-((ℓ:ℝ)^2 * bothAng q))

theorem apart_angle {q : Twin T} (h : valid q) (u : q∈apart T) (ℓ : ℤ) :
    twinAngle q ℓ=blocks q.1.2 (timeOrder q 0) (timeOrder q 1) (timeOrder q 2) (timeOrder q 3) ℓ 0 :=
  alternating_action q.1.2 ℓ (a:=timeOrder q 0) (b:=timeOrder q 1) (c:=timeOrder q 2)
    (d:=timeOrder q 3) h.1.1.le h.1.2.1 u h.2.2.1 h.2.2.2.le

theorem same_angle {q : Twin T} (h : valid q) (u : q∈same T) (ℓ : ℤ) :
    twinAngle q ℓ=blocks q.1.2 (timeOrder q 0) (timeOrder q 2) (timeOrder q 1) (timeOrder q 3) ℓ (ℓ+ℓ) := by
  have e : pairCount q=level (timeOrder q 0) (timeOrder q 2) (timeOrder q 1) (timeOrder q 3) :=
    (two_orders u.1 u.2.1 u.2.2).1
  unfold twinAngle bothAng
  rw [e]
  exact simultaneous _ _ h.1.1.le u.1 u.2.1 u.2.2 h.2.2.2.le

theorem nested_angle {q : Twin T} (h : valid q) (u : q∈nested T) (ℓ : ℤ) :
    twinAngle q ℓ=blocks q.1.2 (timeOrder q 0) (timeOrder q 2) (timeOrder q 3) (timeOrder q 1) ℓ (ℓ+ℓ) := by
  have e : pairCount q=level (timeOrder q 0) (timeOrder q 2) (timeOrder q 3) (timeOrder q 1) :=
    (two_orders u.1 h.2.2.1 u.2).2
  unfold twinAngle bothAng
  rw [e]
  exact simultaneous _ _ h.1.1.le u.1 h.2.2.1 u.2 h.1.2.2.le

theorem crossed_angle {q : Cross T} (h : q∈ordered T) (ℓ : ℤ) :
    exp (-((ℓ:ℝ)^2 * crossedAng q))=
      blocks (path q) (beginAt q) (second q) (third q) (stopAt q) ℓ (ℓ+ℓ) := by
  rw [crossedAng_eq h]
  obtain ⟨a,b,c⟩ := chronological h
  exact simultaneous _ _ h.1.le a b c h.2.2.le

end UV.BandExchange

end

/-! Integrability before any angular damping. This bound permits taking the radial slicing limit after integrating times and spatial data. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def noAngle (d κ m : ℝ) (q : Twin T) :=
  returnWeight κ m d (left q)*returnWeight κ m d (right q)

theorem bare_envelope (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m) :
    Integrable (noAngle d κ m) (twinLaw hT d) := by
  obtain ⟨_,_,hH⟩ := square_majorant hT zero_lt_one 0
  obtain ⟨G,iG,g⟩ := factor_bound (T:=T) hd hk hm 0 0
  let H := fun q : SwitchRadial T => 1+q.2.val q.1.2 ^ (-(9/2):ℝ)
  have iH : Integrable H (switchLaw hT) := by
    haveI := neutral_continuous_radial_probability hT
    exact (integrable_const (1:ℝ)).add (end_moment hT)
  have mf := return_weight_measurable κ m d (T:=T)
  apply (((radLifts hT).1 H iH).mul_prod (iG.mul_prod iG)).mono'
    (((mf.comp left_meas).mul (mf.comp right_meas)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((radLifts hT).2 _ hH)] with q hq
  obtain ⟨⟨s₀,w₀,R₀,c₀,_⟩,s₁,w₁,R₁,c₁,_⟩ := hq
  obtain ⟨p₀,t₀⟩ := g (left q) s₀ w₀ R₀ c₀
  obtain ⟨p₁,t₁⟩ := g (right q) s₁ w₁ R₁ c₁
  let U := (leftRad q.1).2.val (leftRad q.1).1.2
  let V := (rightRad q.1).2.val (rightRad q.1).1.2
  have sq (a : SwitchRadial T) (ha : a.1∈returnTimes T) :
      ((a.2.val a.1.2)⁻¹^2)^2 ≤ H a := by
    have p := a.2.property _ (switch_times ha).2
    unfold H
    rw [←pow_mul,inv_pow,←Real.rpow_natCast,←Real.rpow_neg p.le]
    rcases le_total (a.2.val a.1.2) 1 with h|h
    · apply le_add_of_nonneg_of_le zero_le_one
      exact Real.rpow_le_rpow_of_exponent_ge p h (by norm_num)
    · apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg p.le _)
      exact Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have major : U⁻¹^2*V⁻¹^2 ≤ H (leftRad q.1)+H (rightRad q.1) := by
    have a : (U⁻¹^2)^2 ≤ H (leftRad q.1) := sq _ s₀
    have b : (V⁻¹^2)^2 ≤ H (rightRad q.1) := sq _ s₁
    nlinarith only [a,b,sq_nonneg (U⁻¹^2-V⁻¹^2),sq_nonneg (U⁻¹^2),sq_nonneg (V⁻¹^2)]
  simp only [factor,strength,zero_mul,neg_zero,Real.exp_zero,pow_zero,mul_one] at t₀ t₁
  have u := return_weight_nonneg κ m d (left q)
  have v := return_weight_nonneg κ m d (right q)
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (mul_nonneg u v)]
  calc
    _ ≤ G (left q).2*U⁻¹^2 * (G (right q).2*V⁻¹^2) := mul_le_mul t₀ t₁ v (u.trans t₀)
    _ = U⁻¹^2*V⁻¹^2 * (G (left q).2 * G (right q).2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right major (mul_nonneg p₀ p₁)

end UV.BandExchange

end

/-! Read a continuous history at the right time of the dyadic cell containing each physical point. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.OpticalPairVolume.near_le from UV.NeutralTipContinuousPath
abbrev MeshVec (n : ℕ) := Fin (2^n+1) → ℝ

def projectGrid (n : ℕ) (p : RadialHistory T) : MeshVec n :=
  fun i => p.val (gridTime T n i.val)

def cellIndex (T : ℝ) (n : ℕ) (v : ℝ) : Fin (2^n+1) :=
  ⟨min ⌊(2:ℝ)^n*((T-v)/T)⌋₊ (2^n),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem cellIndex_meas (T : ℝ) (n : ℕ) : Measurable (cellIndex T n) := by
  let f (j : ℕ) := (⟨min j (2^n),Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (2^n+1))
  exact (measurable_of_countable f).comp (show Measurable (fun v:ℝ=>⌊(2:ℝ)^n*((T-v)/T)⌋₊) by fun_prop)

theorem proj_meas (n : ℕ) : Measurable (@projectGrid T n) :=
  measurable_pi_lambda _ fun _ => meas_read _

theorem grid_val (p : RadialHistory T) (hT : 0<T) {v : ℝ} (hv : v∈Icc (0:ℝ) T) :
    Tendsto (fun n => projectGrid n p (cellIndex T n v)) atTop (𝓝 (p.val v)) := by
  have h := sample_limit p (slabCoord hT hv)
  rw [coord_eq hT hv] at h
  apply h.congr
  intro n
  have le := UV.OpticalPairVolume.near_le (slabCoord hT hv) n
  change ⌊(2:ℝ)^n*((T-v)/T)⌋₊ ≤ 2^n at le
  dsimp only [projectGrid,cellIndex]
  rw [min_eq_left le]
  rfl

theorem mesh_dist (hT : 0<T) (n : ℕ) :
    (neutralContinuousRadialLaw hT).map (projectGrid n) =
      (neutralDyadicGrid T n).map (fun p => fun i : Fin (2^n+1) => p i) :=
  neutral_continuous_radial_grid hT n

def gridClock (T : ℝ) (n : ℕ) (N : ℝ→ℝ) (x : MeshVec n) :=
  ∫ v,N v^2 * (x (cellIndex T n v))⁻¹^8 ∂slab T

theorem cell_eval (T : ℝ) (n : ℕ) :
    Measurable (fun q : MeshVec n × ℝ => q.1 (cellIndex T n q.2)) := by
  have h : Measurable (fun q : Fin (2^n+1) × MeshVec n => q.2 q.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  exact h.comp (((cellIndex_meas T n).comp measurable_snd).prodMk measurable_fst)

theorem gridClock_meas (T : ℝ) (n : ℕ) {N : ℝ→ℝ} (m : Measurable N) :
    Measurable (gridClock T n N) :=
  (((m.comp measurable_snd).pow_const (2:ℕ)).mul ((cell_eval T n).inv.pow_const (8:ℕ))
    ).stronglyMeasurable.integral_prod_right'.measurable

theorem gridClock_nn (T : ℝ) (n : ℕ) (N : ℝ→ℝ) (x : MeshVec n) :
    0≤gridClock T n N x := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (by positivity)

end UV.BandExchange

end

/-! Radial time slicing with the angular charge of the full occupation. The shift times need not lie on the slicing grid. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

theorem charge_clock (hT : 0<T) {N : ℝ→ℝ} (m : Measurable N) (b : ∀ v, |N v|≤2)
    (p : RadialHistory T) :
    Tendsto (fun n => gridClock T n N (projectGrid n p)) atTop (𝓝 (ang p N)) := by
  have ct : ContinuousOn (clock p) (Icc 0 T) :=
    (p.val.continuous.continuousOn.inv₀ (fun v hv => (p.property v hv).ne')).pow 8
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ct
  unfold gridClock ang
  apply tendsto_integral_of_dominated_convergence (fun _=>4*A)
  · intro n
    have q := (cell_eval T n).comp (measurable_prodMk_left (x:=projectGrid n p))
    exact ((m.pow_const (2:ℕ)).mul (q.inv.pow_const (8:ℕ))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro v
    let i := cellIndex T n v
    have hx : ‖clock p (gridTime T n i.val)‖ ≤ A := hA _ (gridTime_mem hT n i.val
      (Nat.le_of_lt_succ i.isLt))
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    have c : N v^2 ≤ 4 := by nlinarith [sq_abs (N v),pow_le_pow_left₀ (abs_nonneg _) (b v) 2]
    exact mul_le_mul c hx (norm_nonneg _) (by norm_num)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with v hv
  have z := p.property v (Ioc_subset_Icc_self hv)
  exact (((grid_val p hT (Ioc_subset_Icc_self hv)).inv₀ z.ne').pow 8).const_mul _

def angularSlice (T : ℝ) (n : ℕ) (ℓ : ℤ) (N : ℝ→ℝ) (x : MeshVec n) :=
  exp (-((ℓ:ℝ)^2*gridClock T n N x))

theorem angle_meas (T : ℝ) (n : ℕ) (ℓ : ℤ) {N : ℝ→ℝ} (m : Measurable N) :
    Measurable (angularSlice T n ℓ N) :=
  ((measurable_const.mul (gridClock_meas T n m)).neg).exp

theorem tilt_limit (hT : 0<T) {N : ℝ→ℝ} (m : Measurable N) (b : ∀ v, |N v|≤2) (ℓ : ℤ)
    {F : RadialHistory T → ℂ} (i : Integrable F (neutralContinuousRadialLaw hT)) :
    Tendsto (fun n => ∫ p,F p*(angularSlice T n ℓ N (projectGrid n p):ℂ)
      ∂neutralContinuousRadialLaw hT) atTop
      (𝓝 (∫ p,F p*(exp (-((ℓ:ℝ)^2*ang p N)):ℂ) ∂neutralContinuousRadialLaw hT)) := by
  apply tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
  · intro n
    exact i.aestronglyMeasurable.mul ((angle_meas T n ℓ m).comp
      (proj_meas n)).complex_ofReal.aestronglyMeasurable
  · exact i.norm
  · intro n
    exact ae_of_all _ fun p => by
      rw [norm_mul,Complex.norm_real,angularSlice,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (sq_nonneg _) (gridClock_nn T n N _))))
  apply ae_of_all
  intro p
  have c : Continuous (fun x:ℝ=>F p * (exp (-((ℓ:ℝ)^2*x)):ℂ)) := by fun_prop
  exact c.continuousAt.tendsto.comp (charge_clock hT m b p)

end UV.BandExchange

end

/-! Time slicing the occupation potential inside a joint integral over ordered times, all lifts and the full normal path. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω→RadialHistory T} {N : Ω→ℝ→ℝ}

def occupationFactor (p : Ω→RadialHistory T) (N : Ω→ℝ→ℝ) (ℓ : ℤ) (n : ℕ) (q : Ω) :=
  angularSlice T n ℓ (N q) (projectGrid n (p q))

theorem occupation_meas (mp : Measurable p) (m : Measurable (Function.uncurry N)) (ℓ : ℤ) (n : ℕ) :
    Measurable (occupationFactor p N ℓ n) := by
  have v : Measurable (fun w : Ω × ℝ => projectGrid n (p w.1) (cellIndex T n w.2)) :=
    (cell_eval T n).comp ((((proj_meas n).comp mp).comp measurable_fst).prodMk measurable_snd)
  have h : Measurable (fun q => gridClock T n (N q) (projectGrid n (p q))) :=
    (((m.pow_const (2:ℕ)).mul (v.inv.pow_const (8:ℕ)))).stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_const.mul h).neg.exp

theorem sliced (hT : 0<T) (mp : Measurable p) (m : Measurable (Function.uncurry N))
    (b : ∀ q v, |N q v|≤2) (ℓ : ℤ)
    {F : Ω→ℂ} (i : Integrable F μ) :
    Tendsto (fun n => ∫ q,F q*(occupationFactor p N ℓ n q:ℂ) ∂μ) atTop
      (𝓝 (∫ q,F q*(exp (-((ℓ:ℝ)^2*ang (p q) (N q))):ℂ) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun q => ‖F q‖)
  · intro n
    exact i.aestronglyMeasurable.mul
      (occupation_meas mp m ℓ n).complex_ofReal.aestronglyMeasurable
  · exact i.norm
  · intro n
    exact ae_of_all _ fun q => by
      rw [norm_mul,Complex.norm_real,occupationFactor,angularSlice,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (sq_nonneg _) (gridClock_nn T n (N q) _))))
  apply ae_of_all
  intro q
  have c : Continuous (fun x:ℝ=>F q * (exp (-((ℓ:ℝ)^2*x)):ℂ)) := by fun_prop
  exact (c.tendsto _).comp (charge_clock hT (m.comp (measurable_prodMk_left (x:=q))) (b q) (p q))

def unswitched (w y l : Ω→ℝ) (e b : ℝ) (q : Ω) :=
  (w q:ℂ) * (exp (-(e^2*y q)):ℂ) * Complex.exp (↑(e*(b*l q))*Complex.I)

theorem no_clock_int {w y l : Ω→ℝ} (i : Integrable w μ) (my : Measurable y)
    (ml : Measurable l) (py : ∀ q,0≤y q) (e b : ℝ) :
    Integrable (unswitched w y l e b) μ := by
  have m : Measurable (fun q => (exp (-(e^2*y q)):ℂ) * Complex.exp (↑(e*(b*l q))*Complex.I)) := by
    fun_prop
  apply i.norm.mono'
  · unfold unswitched
    simp only [mul_assoc] at m ⊢
    exact i.ofReal.aestronglyMeasurable.mul m.aestronglyMeasurable
  exact ae_of_all _ fun q => by
    rw [unswitched,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (py _))))

end UV.BandExchange

end

/-! The dyadic angular operators converge in the full ordered path integrals, including the overlapping two-pair interval and both permutations. -/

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
variable (M : Model) (B : SlabProbe M.T) (e b : ℝ)

def rawTwin := unswitched (noAngle (pitch M) M.κ M.m) (twinCost (pitch M))
  (twinRead M.ht (pitch M) B) e b

def rawQuad (f : Bool) := unswitched (crossedWeight M.L M.κ M.m 0 f) (crossedCost M.L f)
  (crossedProbe M.ht M.L B f) e b

theorem count_direct (q : Twin T) (v : ℝ) : |pairCount q v|≤2 := by
  unfold pairCount
  rcases count_cases (left q) v with h|h <;>
    rcases count_cases (right q) v with g|g <;> norm_num [h,g]

def slicedD (S : Set (Twin M.T)) (n : ℕ) :=
  ∫ q in S,rawTwin M B e b q *
    (occupationFactor (fun r : Twin M.T => r.1.2) pairCount M.ℓ n q:ℂ) ∂twinLaw M.ht (pitch M)
def slicedQ (f : Bool) (n : ℕ) :=
  ∫ q,rawQuad M B e b f q *
    (occupationFactor path countCross M.ℓ n q:ℂ) ∂crossLaw M.ht M.L

theorem sliced_value {x y : ℂ} {v : ℕ→ℂ} (h : Tendsto v atTop (𝓝 x)) (e : x=y) :
    Tendsto v atTop (𝓝 y) := e ▸ h

theorem direct_slicing (S : Set (Twin M.T)) :
    Tendsto (slicedD M B e b S) atTop (𝓝 (sourced (retrace M B S) 0 e b)) := by
  have i : IntegrableOn (rawTwin M B e b) S (twinLaw M.ht (pitch M)) :=
    (no_clock_int (bare_envelope M.ht (pitch_pos M) M.hk M.hm) (twinCost_meas _)
      (twinRead_meas M.ht (pitch M) B) (twinCost_nn (pitch_pos M)) e b).integrableOn
  have t := sliced M.ht (p:=fun r : Twin M.T => r.1.2) measurable_fst.snd
    pairCount_meas count_direct M.ℓ i
  refine sliced_value t ?_
  unfold sourced
  apply integral_congr_ae
  apply ae_of_all
  intro q
  simp only [entry,marksAt,retrace,pow_zero,mul_one,dirWeight,rawTwin,unswitched,noAngle,
    bothAng,Complex.ofReal_mul]
  ring

theorem quad_slicing (f : Bool) :
    Tendsto (slicedQ M B e b f) atTop (𝓝 (sourced (quad M B f) 0 e b)) := by
  have h := crossed_probe_integrable M.ht M.hk M.hm M.hL 0 B f 0
  unfold crossedTerm at h
  simp only [pow_zero,mul_one] at h
  have i : Integrable (rawQuad M B e b f) (crossLaw M.ht M.L) :=
    no_clock_int h (crossedCost_meas _ f) (crossedProbe_meas M.ht M.L B f)
      (crossedCost_nn M.hL f) e b
  have t := sliced M.ht path_cont.measurable countCross_meas count_cap M.ℓ i
  refine sliced_value t ?_
  unfold sourced
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=fullLaw M.ht M.L) (ordered_meas M.T)] with q hq
  simp [entry,marksAt,quad,rawQuad,unswitched,crossedWeight,crossedAng_eq hq]
  ring

end UV.BandExchange

end

/-! A smooth, real transverse sine mode with exactly unit polarization. Its compact temporal envelope is one on the entire vacuum slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one
variable (M : Model)

def plateau : ContDiffBump (0:ℝ) where
  rIn := M.T
  rOut := M.T+1
  rIn_pos := M.ht
  rIn_lt_rOut := lt_add_one _

def unitMode := axisMode (pitch M)
def momentum := orderedTorusMomentum (fun _=>pitch M) (unitMode M).winding

def smoothWave (p : ℝ × Spatial) : Spatial :=
  ((plateau M) p.1 * sin ⟪momentum M,p.2⟫) • ((unitMode M).polarization : Spatial)

theorem smooth_data :
    ContDiff ℝ ∞ (smoothWave M) ∧ 0<‖momentum M‖ ∧
    ‖((unitMode M).polarization : Spatial)‖=1 ∧
    (∀ q,⟪momentum M,smoothWave M q⟫=0) ∧
    (∀ t, M.T+1≤|t| → ∀ x,smoothWave M (t,x)=0) := by
  refine ⟨?_,(pitch_pos M).trans_le (ordered_torus_gap (pitch_pos M)
    (fun _ => le_rfl) (unitMode M).nonzero),?_,?_,?_⟩
  · have h : ContDiff ℝ ∞ (plateau M) := (plateau M).contDiff
    unfold smoothWave
    exact ((h.comp contDiff_fst).mul ((contDiff_const.inner ℝ contDiff_snd).sin)).smul contDiff_const
  · simp [unitMode,axisMode]
  · intro q
    simp [smoothWave,real_inner_smul_right,momentum,(unitMode M).transverse]
  · intro t h x
    have u : (plateau M) t=0 := (plateau M).zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact h)
    simp [smoothWave,u]

theorem smooth_slab (t : Icc (0:ℝ) M.T) (x : Spatial) :
    testWave M (t,probePoint M.L x) = smoothWave M (t,x) := by
  have h : (plateau M) t=1 := by
    apply (plateau M).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact t.property.2
  change ((-Complex.I)*UnitAddTorus.mFourier (unitMode M).winding (probePoint M.L x)).re •
    ((unitMode M).polarization:Spatial)=_
  rw [probe_point_character]
  simp [smoothWave,h,twoBandDisplacementWave,momentum,pitch,real_inner_comm x,
    Complex.mul_re,Complex.exp_im]

end UV.BandExchange

end

/-! Invert the carrier-time oscillator covariance on a smooth compact pulse. This is the actual Maxwell source shift on a fixed nonzero spatial mode. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def drive (d : ℝ) (χ : ℝ→ℝ) (v : ℝ) := d^2*χ v-deriv (deriv χ) v
def integrand (d : ℝ) (χ : ℝ→ℝ) (t v : ℝ) := exp (-(d*|t-v|))*drive d χ v

theorem smooth_next {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (deriv χ) :=
  ContDiff.deriv' (n:=∞) h

theorem drive_smooth (d : ℝ) {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (drive d χ) := (contDiff_const.mul h).sub (smooth_next (smooth_next h))

theorem ij (d t : ℝ) {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ) :
    Continuous (integrand d χ t) := by
  have a := (drive_smooth d h).continuous
  unfold integrand
  fun_prop

def primitive (k t : ℝ) (χ : ℝ→ℝ) (s : ℝ) :=
  exp (k*(s-t))*(k*χ s - deriv χ s)

theorem fundamental (k t : ℝ) {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ) (s : ℝ) :
    HasDerivAt (primitive k t χ) (exp (k*(s-t))*drive k χ s) s := by
  have a := (h.differentiable (by simp) s).hasDerivAt
  have b := ((smooth_next h).differentiable (by simp) s).hasDerivAt
  convert ((((hasDerivAt_id' s).sub_const t).const_mul k).exp.mul ((a.const_mul k).sub b)) using 1
  simp only [drive,Pi.sub_apply]
  ring

theorem green_interval {a b t : ℝ} (d : ℝ) {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ)
    (ha : a≤t) (hb : t≤b) (ua : χ a=0) (ub : χ b=0) (va : deriv χ a=0) (vb : deriv χ b=0) :
    (∫ v in a..b,integrand d χ t v)=2*d*χ t := by
  have c := ij d t h
  have l : (∫ v in a..t,integrand d χ t v) = primitive d t χ t-primitive d t χ a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive d t χ) ?_ (c.intervalIntegrable a t)
    intro v hv
    rw [uIcc_of_le ha] at hv
    rw [integrand,abs_of_nonneg (sub_nonneg.mpr hv.2),show -(d*(t-v))=d*(v-t) by ring]
    exact fundamental d t h v
  have r : (∫ v in t..b,integrand d χ t v) = primitive (-d) t χ b-primitive (-d) t χ t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive (-d) t χ) ?_ (c.intervalIntegrable t b)
    intro v hv
    rw [uIcc_of_le hb] at hv
    have g := fundamental (-d) t h v
    rw [integrand,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv.1),←neg_mul]
    simpa only [drive,neg_sq] using g
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable a t)
    (c.intervalIntegrable t b),l,r]
  simp [primitive,ua,ub,va,vb]
  ring

end UV.BandExchange

end

/-! A compact smooth source produces the full time plateau at the physical nonzero momentum. The temporal convolution is over the carrier line. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one
variable (M : Model)

def sourceTime := drive ‖momentum M‖ (plateau M)

theorem away {χ : ℝ→ℝ} {R : ℝ} (h : ∀ v,R<|v| → χ v=0) (v : ℝ) (hv : R<|v|) :
    deriv χ v=0 := by
  have e : χ =ᶠ[𝓝 v] (fun _=>0) :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hv)).mono h
  rw [e.deriv_eq,deriv_const']

theorem pulse_zero (v : ℝ) (hv : M.T+1<|v|) : (plateau M) v=0 :=
  (plateau M).zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact hv.le)

theorem source_zero (v : ℝ) (hv : M.T+1<|v|) : sourceTime M v=0 := by
  simp [sourceTime,drive,pulse_zero M v hv,away (away (pulse_zero M)) v hv]

theorem compact_source : ContDiff ℝ ∞ (sourceTime M) ∧ HasCompactSupport (sourceTime M) := by
  refine ⟨drive_smooth _ (plateau M).contDiff,?_⟩
  apply HasCompactSupport.intro (isCompact_Icc (a:=-(M.T+1)) (b:=M.T+1))
  intro v hv
  exact source_zero M v (lt_of_not_ge fun h => hv (abs_le.mp h))

theorem source_shift (t : Icc (0:ℝ) M.T) :
    (∫ v,exp (-(‖momentum M‖*|(t:ℝ)-v|))*sourceTime M v/(2*‖momentum M‖))=1 := by
  let A := M.T+2
  have hA : M.T+1<A := by dsimp [A];linarith
  have p := M.ht
  have a : -A≤(t:ℝ) := by linarith [t.property.1]
  have b : (t:ℝ)≤A := by linarith [t.property.2]
  have l : M.T+1<|-A| := by rw [abs_neg];exact hA.trans_le (le_abs_self A)
  have r : M.T+1<|A| := hA.trans_le (le_abs_self _)
  have c := green_interval ‖momentum M‖ (plateau M).contDiff a b
    (pulse_zero M _ l) (pulse_zero M _ r) (away (pulse_zero M) _ l) (away (pulse_zero M) _ r)
  have one : (plateau M) t=1 := by
    apply (plateau M).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact t.property.2
  rw [intervalIntegral.integral_of_le (a.trans b),one,mul_one] at c
  have zero (v : ℝ) (h : v∉Ioc (-A) A) : integrand ‖momentum M‖ (plateau M) t v=0 := by
    have u : M.T+1<|v| := by
      by_contra! bad
      obtain ⟨x,y⟩ := abs_le.mp bad
      exact h ⟨by linarith,by linarith⟩
    change _ * sourceTime M v=0
    rw [source_zero M _ u,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero] at c
  rw [integral_div]
  exact (div_eq_iff (mul_pos (by norm_num : (0:ℝ)<2) (smooth_data M).2.1).ne').mpr
    (c.trans (one_mul _).symm)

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
  simp [coefficient,norm_pow,Real.norm_of_nonneg p]

theorem coefficient_diverges {j : ℕ} (hj : Even j) {n : ℕ} (inf : absMass P n j=⊤) :
    ¬Integrable (coefficient P j n) P.μ := by
  intro i
  have v : Integrable (bare P n j) P.μ := by
    refine (i.norm.mul_const (n.factorial:ℝ)).congr ?_
    apply ae_of_all
    intro q
    change ‖coefficient P j n q‖ * (n.factorial:ℝ)=bare P n j q
    rw [coefficient_norm P hj,div_mul_cancel₀ _ (by positivity)]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt v.2 |>.ne inf

end UV.BandExchange

end

/-! The true Taylor factorial and the contractible sector. Radius cutoffs are compared to a logarithm on the same geometric grid. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable (M : Model)

theorem log_scale {R : ℝ} (p : 0<R) (n : ℕ) :
    Real.log (R/radius R n)=(n:ℝ)*Real.log 2 := by
  rw [radius,show R/(R*(1/2:ℝ)^n)=(2:ℝ)^n by rw [div_pow,one_pow]; field_simp,
    Real.log_pow]

theorem log_amount {c : ℝ≥0∞} (p : 0<c) {R : ℝ} (hR : 0<R) :
    ∃ C>0,∀ n : ℕ,ENNReal.ofReal (C*Real.log (R/radius R n)) ≤ n • c := by
  let d := min c 1
  have pd : 0<d := lt_min p zero_lt_one
  have fd : d≠⊤ := ne_of_lt ((min_le_right c 1).trans_lt ENNReal.one_lt_top)
  have q := ENNReal.toReal_pos pd.ne' fd
  have b : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨d.toReal / Real.log 2,div_pos q b,?_⟩
  intro n
  rw [log_scale hR,show d.toReal/Real.log 2*(n*Real.log 2)=n*d.toReal by field_simp,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_toReal fd,nsmul_eq_mul]
  exact mul_le_mul_left' (min_le_left _ _) _

def coeffSize (f : Bool) (j : ℕ) (q : Cross M.T) :=
  ENNReal.ofReal ‖coefficient (quad M (testWave M) f) j (critical j) q‖

theorem factorial_mass (f : Bool) {j : ℕ} (hj : Even j) (S : Set (Cross M.T)) :
    (∫⁻ q in S,coeffSize M f j q ∂crossLaw M.ht M.L) =
    ENNReal.ofReal ((↑(critical j).factorial:ℝ)⁻¹) *
      (∫⁻ q in S,marked M.ht M.L M.κ M.m M.ℓ j f q ∂crossLaw M.ht M.L) := by
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro q
  rw [coeffSize,coefficient_norm _ hj,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),quad_bare]

theorem logarithmic {j : ℕ} (hj : Even j) :
    ∃ R>0, ∃ C>0, ∀ f : Bool,
      (∀ n : ℕ, ENNReal.ofReal (C*Real.log (R/radius R n)) ≤
        ∫⁻ q in truncated M.T R n,coeffSize M f j q ∂crossLaw M.ht M.L) ∧
      (∫⁻ q in contractible M.T,coeffSize M f j q ∂crossLaw M.ht M.L)=⊤ := by
  obtain ⟨R,p,c,hc,h⟩ := crossed_diverges M.ht M.hL M.hk M.hm M.ℓ j
  let w := ENNReal.ofReal ((↑(critical j).factorial:ℝ)⁻¹)
  have hw : 0<w := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨C,hC,g⟩ := log_amount (ENNReal.mul_pos hw.ne' hc.ne') p
  refine ⟨R,p,C,hC,fun f => ⟨fun n => ?_,?_⟩⟩
  · rw [factorial_mass M f hj]
    refine (g n).trans ?_
    rw [nsmul_eq_mul, mul_left_comm,←nsmul_eq_mul]
    exact mul_le_mul_left' ((h f).1 n) _
  · rw [factorial_mass M f hj,(h f).2.1,ENNReal.mul_top hw.ne']

end UV.BandExchange

end

/-! Unfold all four independent cell lifts. The winding chosen on the closing displacement is a total winding, with no restriction on the other three. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.density_formula from UV.ExchangeDirectMass
open private UV.SectorPlane.product_bounds from UV.ContinueTwoBandFourierPolygonLifts
variable {L r : ℝ}

theorem heat_lattice (hk : 0<κ) (hL : 0<L) (hr : 0<r) (x : Spatial) :
    Summable (fun k => heat κ r (x+orderedHopLattice L k)) := by
  have a := (orderedHop_winding_summable (c:=(4*κ*r)⁻¹) (by positivity) hL (-x)).mul_left
    (((4*π*(κ*r))^(3/2:ℝ))⁻¹)
  apply a.congr
  intro k
  rw [heat,UV.ClosedReturn.density_formula (by positivity),orderedHopWindingGaussian,
    sub_neg_eq_add,add_comm _ x,neg_mul,div_eq_inv_mul _ (4*κ*r)]

abbrev QuadEdge := Fin 4→Spatial

def turn (z : QuadEdge) : QuadEdge := ![z 1,z 2,z 3,z 0]
def undo (u : Fin 4→ℝ) : Fin 4→ℝ := ![u 3,u 0,u 1,u 2]
def freeTurn (L : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :=
  turn (orderedHopSpatialIncrements (orderedHopLattice L w) z)
def envelope (κ : ℝ) (u : Fin 4→ℝ) (z : QuadEdge) := ∏ i,heat κ (u i) (z i)

theorem turn_cont : Continuous turn := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [turn] <;> fun_prop

theorem turn_prod (κ : ℝ) (u : Fin 4→ℝ) (z : QuadEdge) :
    envelope κ u (turn z)=envelope κ (undo u) z := by
  simp [envelope,turn,undo,Fin.prod_univ_four]
  ring

theorem lattice_entry (hk : 0<κ) (hL : 0<L) {u : Fin 4→ℝ} (hu : ∀ i,0<u i)
    {F : QuadEdge→ℂ} (bd : ∀ z,‖F z‖≤envelope κ u z) (v : QuadEdge) :
    Summable (fun k : Fin 4→OrderedHopWinding => F (turn (fun j => v j+orderedHopLattice L (k j)))) := by
  let b (j : Fin 4) (k : OrderedHopWinding) := heat κ (undo u j) (v j+orderedHopLattice L k)
  have p : ∀ j,0<undo u j := by
    intro j
    fin_cases j <;> simp [undo,hu]
  have hb := UV.SectorPlane.product_bounds b (fun j=>heat_lattice hk hL (p j) _) (fun _ _=>heat_nn ..)
  apply hb.of_norm_bounded
  intro k
  exact (bd _).trans_eq (turn_prod κ u _)

theorem free_coordinates (L : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :
    freeTurn L w z= ![z 0,z 1,z 2,orderedHopLattice L w - ∑ i,z i] := by
  funext i
  fin_cases i <;> rfl

theorem free_continuous (L : ℝ) (w : OrderedHopWinding) :
    Continuous (freeTurn L w) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [free_coordinates] <;> fun_prop

theorem free_size (L : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :
    ∑ i,freeTurn L w z i=orderedHopLattice L w := by
  simp [free_coordinates,Fin.sum_univ_four,Fin.sum_univ_three]

theorem free_edges (L : ℝ) (q : Cross T) :
    freeTurn L (wind q) (shape q)=step L q := by
  funext i
  fin_cases i <;> simp [free_coordinates,Fin.sum_univ_three,step,exchangeEdges]
  abel

end UV.BandExchange

end

/-! The one-winding displacement integral is the four-vertex torus kernel with the three independent cell positions integrated out. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.density_cap from UV.SwitchedReturnHeat
variable {L : ℝ} {u : Fin 4→ℝ}

def windFactor (κ L : ℝ) (u : Fin 4→ℝ) (w : OrderedHopWinding) :=
  heatC κ 0*(u 3)^(-(3/2):ℝ)*orderedHopWindingGaussian (rate κ) L 0 w

theorem unfolded_budget (hk : 0<κ) (hu : ∀ i,u i∈Ioc (0:ℝ) 1)
    (L : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :
    envelope κ u (freeTurn L w z) ≤ windFactor κ L u w*liftHeat κ u z := by
  let V := freeTurn L w z
  let W := orderedHopWindingGaussian (rate κ) L 0 w
  let K := ((4*π*(2*κ))^(3/2:ℝ))⁻¹
  have e : exp (-rate κ * ‖∑ i, V i‖^2)=W := by simp [V,W,free_size,orderedHopWindingGaussian]
  have b := wind_reserve hk 0 u hu V
  rw [pow_zero,one_mul,e] at b
  have split : ∏ i,heat (2*κ) (u i) (V i) =
      liftHeat κ u z * heat (2*κ) (u 3) (V 3) := by
    simp [Fin.prod_univ_four,liftHeat,Fin.prod_univ_three,V,free_coordinates]
  rw [split] at b
  have c : heat (2*κ) (u 3) (V 3) ≤ K*(u 3)^(-(3/2):ℝ) :=
    UV.ClosedReturn.density_cap (by positivity) (hu _).1 le_rfl _
  have h : 0≤liftHeat κ u z := Finset.prod_nonneg fun _ _ => heat_nn ..
  apply b.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c h)
    (mul_nonneg (reserve_pos hk _).le (show 0≤W from exp_nonneg _))).trans_eq
  unfold windFactor heatC
  dsimp only [K,W]
  ring

theorem vertex_unfold (hk : 0<κ) (hL : 0<L) (hu : ∀ i,u i∈Ioc (0:ℝ) 1)
    (base : Spatial) (F : QuadEdge→ℂ) (mf : Measurable F) (bd : ∀ z,‖F z‖≤envelope κ u z) :
    (∫ v in orderedHopSpatialCell L 3,∑' k : Fin 4 → OrderedHopWinding,
      F (turn (fun j => orderedHopSpatialIncrements 0 (twoBandRawDifferences base v) j+
        orderedHopLattice L (k j)))) =
      ∑' w,∫ z,F (freeTurn L w z) := by
  have mass := mass_lifts hk (u:=u) (fun i=>(hu i).1)
  have hi : Integrable (liftHeat κ u) := Integrable.of_integral_ne_zero (by rw [mass]; norm_num)
  have g (w) (z) : ‖F (freeTurn L w z)‖ ≤ windFactor κ L u w*liftHeat κ u z :=
    (bd _).trans (unfolded_budget hk hu L w z)
  have i (w) : Integrable (fun z => F (freeTurn L w z)) :=
    (hi.const_mul _).mono' (mf.comp (free_continuous L w).measurable).aestronglyMeasurable (.of_forall (g w))
  have s : Summable (windFactor κ L u) :=
    (orderedHop_winding_summable (rate_pos hk) hL 0).mul_left _
  have hs : Summable (fun w => ∫ z,‖F (freeTurn L w z)‖) := by
    refine s.of_nonneg_of_le (fun _ => integral_nonneg fun _=>norm_nonneg _) ?_
    intro w
    exact (integral_mono (i w).norm (hi.const_mul _) (g w)).trans_eq
      (by rw [integral_const_mul,mass,mul_one])
  exact twoBand_raw_vertex_winding_unfold (n:=3) hL base (fun z => F (turn z))
    (mf.comp turn_cont.measurable)
    (fun v => lattice_entry hk hL (u:=u) (fun i=>(hu i).1) bd (orderedHopSpatialIncrements 0 v)) i hs

end UV.BandExchange

end

/-! A cell kernel on the four lifted vertices at fixed times and radial path. Closing-edge winding is invisible to the intermediate Gauss occupation. -/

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

def replaceLifts (q : Cross T) (w : OrderedHopWinding) (z : ExchangeShape) : Cross T :=
  (q.1,gaps q,w,base q,z)
def partialPath (q : Cross T) (v : QuadEdge) :=
  replaceLifts q 0 (fun i => v i.castSucc)

theorem partialPath_cont (q : Cross T) : Continuous (partialPath q) := by
  unfold partialPath replaceLifts
  fun_prop

variable (M : Model) (B : SlabProbe M.T) (f : Bool) (q : Cross M.T)

def liftY (v : QuadEdge) := exchangeHalfVariance (pitch M) (M.L^3)
    (startPoint (partialPath q v)) v (depth f q) (crossTime f q) +
    crossedGauss M.L f (partialPath q v)

def liftProbe (v : QuadEdge) :=
  ∑ i,probeChord M.L B (boundedTime M.ht f q i) (depth f q i)
    (startPoint (partialPath q v) i) (v i)

def liftPay (v : QuadEdge) :=
  exp (-(2*M.m*massTime q))*exp (-((M.ℓ:ℝ)^2*crossedAng q))*envelope M.κ (depth f q) v

def liftKernel (e b : ℝ) (v : QuadEdge) : ℂ :=
  (liftPay M f q v:ℂ) * (exp (-(e^2*liftY M f q v)):ℂ) *
    Complex.exp (↑(e*(b*liftProbe M B f q v))*Complex.I)

theorem liftY_meas : Measurable (liftY M f q) := by
  refine Measurable.add ?_ ((crossedGauss_meas M.L f).comp (partialPath_cont q).measurable)
  exact meas_maxwell _ _ (x:=fun v=>startPoint (partialPath q v)) (z:=id)
    (u:=fun _=>depth f q) (t:=fun _=>crossTime f q)
    (fun i=>(start_cont i).measurable.comp (partialPath_cont q).measurable)
    (fun i=>measurable_pi_apply i) (fun _=>measurable_const) (fun _=>measurable_const)

theorem liftProbe_meas : Measurable (liftProbe M B f q) := by
  apply Finset.measurable_sum
  intro i _
  exact (probe_chord_continuous M.L B).measurable.comp
    (measurable_const.prodMk (((start_cont i).measurable.comp (partialPath_cont q).measurable).prodMk
      (measurable_pi_apply i)))

theorem liftPay_meas : Measurable (liftPay M f q) := by
  apply Measurable.mul measurable_const
  apply Finset.measurable_prod
  intro i _
  unfold heat twoBandDisplacementDensity
  fun_prop

theorem kernel_meas (e b : ℝ) : Measurable (liftKernel M B f q e b) := by
  have y := liftY_meas M f q
  have v := liftProbe_meas M B f q
  have w := liftPay_meas M f q
  unfold liftKernel
  fun_prop

end UV.BandExchange

end

/-! The unreduced torus sum with four independent winding indices equals the single-winding chart for each real electric charge and source amplitude. -/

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

variable (M : Model) (B : SlabProbe M.T) (f : Bool) (q : Cross M.T)

theorem kernel_bound (hq : q∈ordered M.T) (e b : ℝ) (v : QuadEdge) :
    ‖liftKernel M B f q e b v‖ ≤ envelope M.κ (depth f q) v := by
  have p : 0≤liftY M f q v := add_nonneg (maxwell_nn (pow_pos M.hL 3) ..)
    (gaussAction_nn _ (pow_pos M.hL 3) ..)
  have a : 0≤massTime q := by
    unfold massTime
    linarith only [hq.2.1 0,hq.2.1 1,hq.2.1 2]
  have y : 0≤crossedAng q := by rw [crossedAng_eq hq]; exact ang_nn ..
  have w : 0≤envelope M.κ (depth f q) v := Finset.prod_nonneg fun _ _=>heat_nn ..
  have r : 0≤liftPay M f q v := mul_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _)) w
  rw [liftKernel,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg r,Real.norm_of_nonneg (exp_pos _).le]
  apply le_trans (mul_le_of_le_one_right r (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) p))))
  apply mul_le_of_le_one_left w
  have m := M.hm
  rw [←exp_add,exp_le_one_iff]
  exact add_nonpos (neg_nonpos.mpr (by positivity)) (neg_nonpos.mpr (by positivity))

theorem projected_lifts (L : ℝ) (p : Cross T) (w : OrderedHopWinding) (z : ExchangeShape) :
    (fun i : Fin 3 => freeTurn L w z i.castSucc)=z ∧
    step L (replaceLifts p w z)=freeTurn L w z := by
  refine ⟨?_,(free_edges L (replaceLifts p w z)).symm⟩
  funext i
  fin_cases i <;> rfl

theorem matches_lifts (e b : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :
    liftKernel M B f q e b (freeTurn M.L w z) =
      entry (quad M B f) 0 e b (replaceLifts q w z) := by
  have h : partialPath q (freeTurn M.L w z)=replaceLifts q 0 z := by
    unfold partialPath
    rw [(projected_lifts M.L q w z).1]
  simp only [entry,marksAt,pow_zero,mul_one,quad,liftKernel,liftY,liftPay,liftProbe,
    crossedWeight,crossedCost,crossedPhoton,crossedProbe,spatial,envelope,heat,
    (projected_lifts M.L q w z).2,h]
  rfl

theorem four_vertices (hq : q∈ordered M.T) (hu : ∀ i,depth f q i∈Ioc (0:ℝ) 1) (e b : ℝ) :
    (∫ v in orderedHopSpatialCell M.L 3,∑' k : Fin 4→OrderedHopWinding,
      liftKernel M B f q e b (turn (fun i => orderedHopSpatialIncrements 0
        (twoBandRawDifferences (base q) v) i + orderedHopLattice M.L (k i)))) =
      ∑' w,∫ z,entry (quad M B f) 0 e b (replaceLifts q w z) := by
  rw [vertex_unfold M.hk M.hL hu (base q) _ (kernel_meas M B f q e b) (kernel_bound M B f q hq e b)]
  exact tsum_congr fun w => integral_congr_ae (.of_forall fun z => matches_lifts M B f q e b w z)

end UV.BandExchange

end

/-! Ordered absolute hop times and strictly positive time gaps have exactly the same volume element, including the slab boundary conditions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def clockMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;1,1,0;1,1,1]
def later (s : ℝ) (g : Gaps) : Gaps :=
  ![s+g 0,s+g 0+g 1,s+g 0+g 1+g 2]

def remaining (T s : ℝ) := {x : Gaps | 0<s ∧ s<x 0 ∧ x 0<x 1 ∧ x 1<x 2 ∧ x 2<T}

theorem clock_det : clockMatrix.det=1 := by
  rw [Matrix.det_fin_three]
  change (1:ℝ)*1*1-1*0*1-0*1*1+0*0*1+0*1*1-0*1*1=1
  norm_num

theorem later_preserves (s : ℝ) : MeasurePreserving (later s) volume volume := by
  have h : MeasurePreserving (Matrix.toLin' clockMatrix) volume volume := by
    refine ⟨(Matrix.toLin' clockMatrix).continuous_of_finiteDimensional.measurable,?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [clock_det]; norm_num),clock_det]
    simp
  have e : later s = (fun x : Gaps => (fun _ => s)+x) ∘ Matrix.toLin' clockMatrix := by
    funext g i
    fin_cases i <;> simp [later,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_three,
      clockMatrix,add_assoc]
  rw [e]
  exact (measurePreserving_add_left volume (fun _ : Fin 3 => s)).comp h

theorem remaining_meas (T s : ℝ) : MeasurableSet (remaining T s) := by
  by_cases p : 0<s
  · simp only [remaining,p,true_and]
    exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      ((measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
      ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 2)).inter
      (measurableSet_lt (measurable_pi_apply 2) measurable_const)))
  · simp [remaining,p]

theorem ordered_gaps (T s : ℝ) :
    later s ⁻¹' remaining T s = {g|chart T s g} := by
  ext g
  simp [remaining,later,chart,Fin.forall_fin_succ,and_assoc]

theorem time_chart (T s : ℝ) :
    Measure.map (later s) (volume.restrict {g|chart T s g})=volume.restrict (remaining T s) := by
  rw [←ordered_gaps,←Measure.restrict_map (later_preserves s).measurable (remaining_meas T s),
    (later_preserves s).map_eq]

end UV.BandExchange

end

/-! The switched two-pair obstruction. The hypotheses in Model are precisely positivity of the slab, box, heat scale and mass, and a nonzero integer shift. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one
variable (M : Model)

def finiteOrders {Ω : Type} [MeasurableSpace Ω] (P : ChartLaw Ω) :=
  ∀ j n,Integrable (coefficient P j n) P.μ

def obstructionAt (j k : ℕ) :=
  electric j (critical j)=k ∧
  (∀ f,¬Integrable (coefficient (quad M (testWave M) f) j (critical j)) (crossLaw M.ht M.L)) ∧
  ∃ R>0, ∃ C>0, ∀ f : Bool,
    (∀ n : ℕ, ENNReal.ofReal (C*Real.log (R/radius R n)) ≤
      ∫⁻ q in truncated M.T R n,coeffSize M f j q ∂crossLaw M.ht M.L) ∧
    (∫⁻ q in contractible M.T,coeffSize M f j q ∂crossLaw M.ht M.L)=⊤

theorem order_loss {j k : ℕ} (hj : Even j) (e : electric j (critical j)=k) :
    obstructionAt M j k :=
  ⟨e,fun f => coefficient_diverges _ hj (quad_infinite M f j),logarithmic M hj⟩

theorem finite_sectors (B : SlabProbe M.T) :
    finiteOrders (single M B) ∧ finiteOrders (independent (single M B)) ∧
    ∀ S,finiteOrders (retrace M B S) :=
  ⟨coefficient_int _ (single_full M B),coefficient_int _ (lower_full M B),
    fun S => coefficient_int _ (retrace_full M B S)⟩

theorem two_pair_source :
    ContDiff ℝ ∞ (smoothWave M) ∧ 0<‖momentum M‖ ∧
    ‖((unitMode M).polarization : Spatial)‖=1 ∧
    (∀ q,⟪momentum M,smoothWave M q⟫=0) ∧
    (∀ t : Icc (0:ℝ) M.T,∀ x,testWave M (t,probePoint M.L x)=smoothWave M (t,x)) ∧
    ContDiff ℝ ∞ (sourceTime M) ∧ HasCompactSupport (sourceTime M) ∧
    ∀ t : Icc (0:ℝ) M.T,
      (∫ v,exp (-(‖momentum M‖*|(t:ℝ)-v|))*sourceTime M v/(2*‖momentum M‖))=1 := by
  obtain ⟨c,p,u,a,_⟩ := smooth_data M
  exact ⟨c,p,u,a,smooth_slab M,(compact_source M).1,(compact_source M).2,source_shift M⟩

theorem seam_uv_two_pair :
    obstructionAt M 0 110 ∧ obstructionAt M 2 120 ∧
    Tendsto (vacuumDifference M) (𝓝[>] 0) atTop ∧
    Tendsto (responseDifference M) (𝓝[>] 0) atBot ∧
    ∃ μ,common μ ∧ ∀ θ, ¬Peano 55 (vacuum M μ θ) ∧ ¬Peano 60 (response M μ θ) ∧
      ¬twoSided 110 (electricVac M μ θ) ∧ ¬twoSided 120 (electricResponse M μ θ) := by
  obtain ⟨μ,hμ⟩ := field_exists
  exact ⟨order_loss M ⟨0,rfl⟩ rfl,order_loss M ⟨1,rfl⟩ rfl,
    vacuum_order M,response_order M,μ,hμ,fun θ => ⟨vacuum_jet M μ θ hμ,response_jet M μ θ hμ,charge_obstruction M μ θ hμ⟩⟩

end UV.BandExchange

end


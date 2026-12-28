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
  refine (measureReal_mono (μ:=μ) sub).trans ?_
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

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
  apply (measurableSet_le measurable_const meas_modulus).inter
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
    simp [ExchangeShape,Spatial,finrank_pi,finrank_euclideanSpace]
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
    (measurable_of_countable _).comp wind_meas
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


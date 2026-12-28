import UV.ContinueRepairResultKinetic
import UV.GaussianSymbol
import UV.ContinueOrderedTorusShell
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import UV.ContinueTwoBandSpectralPulse
import UV.ContinueOrderedTorusTree
import UV.ContinueOrderedTorusMarks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import UV.ContinueRepairResultTransfer
import UV.MovingSeamTrace
import UV.ContinueTwoBandFourierCycles
import Mathlib.MeasureTheory.Integral.Pi
import UV.ContinueTwoBandDeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import UV.ContinueTwoBandFourierWilsonPath
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! A compact smooth chart for the order-one-half kinetic square root. The added boundary s = 0 represents large spatial momentum. It does not change the temporal component of the sector plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

abbrev K := ChargeSpatialMomentum
abbrev Z := ℝ × K

def scaledTail (τ : ℝ) (z : Z) := expNegInvGlue (z.1^2/(2*τ*‖z.2‖^2))
def shellRad (m τ : ℝ) (z : Z) := (m*z.1)^2+‖z.2‖^2*(1-scaledTail τ z)
def shell (m τ : ℝ) (z : Z) := Real.sqrt (Real.sqrt (shellRad m τ z)-m*z.1)
def outside : Set Z := {z | z.2 ≠ 0}

theorem outside_open : IsOpen outside :=
  isOpen_ne_fun continuous_snd continuous_const

theorem tail_lt (τ : ℝ) (z : Z) : scaledTail τ z < 1 := by
  unfold scaledTail expNegInvGlue
  split_ifs with h
  · exact zero_lt_one
  · exact exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr (lt_of_not_ge h)))

theorem strict_radical (m τ : ℝ) (z : Z) (hz : z ∈ outside) :
    (m*z.1)^2 < shellRad m τ z :=
  lt_add_of_pos_right _ (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
    (sub_pos.mpr (tail_lt τ z)))

theorem shell_smooth (m : ℝ) {τ : ℝ} (hτ : 0<τ) :
    ContDiffOn ℝ ∞ (shell m τ) outside := by
  intro z hz
  have hu : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
  have hs : ContDiffAt ℝ ∞ (fun y : Z => m*y.1) z := contDiffAt_const.mul contDiffAt_fst
  have hr : ContDiffAt ℝ ∞ (fun y : Z => ‖y.2‖^2) z :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt
  have ha : ContDiffAt ℝ ∞ (scaledTail τ) z :=
    expNegInvGlue.contDiff.contDiffAt.comp z
      ((contDiffAt_fst.pow 2).div (contDiffAt_const.mul hr)
        (show (2*τ:ℝ)*‖z.2‖^2 ≠ 0 by positivity))
  have hf : ContDiffAt ℝ ∞ (shellRad m τ) z :=
    (hs.pow 2).add (hr.mul (contDiffAt_const.sub ha))
  have hb := strict_radical m τ z hz
  have hp := (sq_nonneg _).trans_lt hb
  have hl : m*z.1 < Real.sqrt (shellRad m τ z) :=
    (le_abs_self _).trans_lt (by rw [←Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hb)
  exact (((hf.sqrt hp.ne').sub hs).sqrt (sub_pos.mpr hl).ne').contDiffWithinAt

def zoom (s : ℝ) (k : K) : Z := (s,s • k)

theorem zoom_radius {m τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (k : K) :
    shellRad m τ (zoom s k) = (s * diagonal m τ k)^2 := by
  rw [shellRad,mul_pow s,diagonal_sq hτ.le,energy_sq]
  by_cases hk : k = 0
  · simp [zoom,hk,mul_pow,mul_comm]
  have hu : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have he : scaledTail τ (zoom s k) = attenuation τ k ^ 2 := by
    simp only [scaledTail,zoom,norm_smul,Real.norm_of_nonneg hs.le,expNegInvGlue,if_neg
      (show ¬ s^2/(2*τ*(s*‖k‖)^2) ≤ 0 by exact not_le_of_gt (by positivity))]
    rw [attenuation,pow_two (Real.exp _),←Real.exp_add]
    congr 1
    field_simp
    ring
  rw [he]
  simp only [zoom,norm_smul,Real.norm_of_nonneg hs.le]
  ring

theorem shell_zoom {m τ s : ℝ} (hm : 0<m) (hτ : 0<τ) (hs : 0<s) (k : K) :
    shell m τ (zoom s k) = Real.sqrt s * repairKineticRoot m τ k := by
  obtain hd := hm.trans_le (repair_diagonal_lower hm hτ.le k)
  rw [shell,zoom_radius hτ hs,Real.sqrt_sq (mul_pos hs hd).le,repairKineticRoot,
    ←Real.sqrt_mul hs.le]
  congr 1
  change s * diagonal m τ k - m*s = _
  ring

end UV.FixedShell

end

/-! Absorb the polynomial cost of Wilson transfers in a strictly positive fraction of the optical width, and Gaussian momentum powers in half of a charged lapse. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

theorem polynomial_loss {a : ℝ} (ha : 0<a) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 0≤x →
      (1+x)^n ≤ C*exp (a*x) := by
  refine ⟨a⁻¹^n * n.factorial * exp a,by positivity,fun x hx => ?_⟩
  have hf : 0<(n.factorial:ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp (pow_div_factorial_le_exp (a*(1+x)) (by positivity) n)
  calc
    _ = a⁻¹^n * (a*(1+x))^n := by rw [←mul_pow,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    _ ≤ a⁻¹^n * (exp (a*(1+x))*n.factorial) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_add,mul_one,exp_add]; ring

theorem gaussian_loss {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 0≤x →
      (1+x)^n * exp (-(τ*x^2)) ≤ C*exp (-(τ/2*x^2)) := by
  obtain ⟨C,hC,h⟩ := polynomial_loss (half_pos hτ) n
  refine ⟨2^n*C,by positivity,fun x hx => ?_⟩
  have hr : 1+x ≤ 2*(1+x^2) := by nlinarith [sq_nonneg (x-1/4)]
  have hv := (pow_le_pow_left₀ (by positivity) hr n)
  rw [mul_pow] at hv
  have hu := hv.trans (mul_le_mul_of_nonneg_left (h (x^2) (sq_nonneg x)) (by positivity))
  refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans_eq ?_
  rw [←mul_assoc, mul_assoc (_ * C),←exp_add]
  ring_nf

theorem temporal_loss {a : ℝ} (ha : 0<a) (n : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ x : ℝ, 0≤x →
      (1+x)^n * exp (-(a*x)) ≤ B*exp (-(a/2*x)) := by
  obtain ⟨C,hC,h⟩ := polynomial_loss (half_pos ha) n
  refine ⟨C,hC,fun x hx => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h x hx) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,←exp_add]
  ring_nf

end UV.FixedShell

end

/-! The sampled scalar potential is removed by its time primitive. Keep the compensating phase at charged endpoints and a separate real angular frequency on each Coulomb line. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

def scalarWidth (ν : ℝ) : ℝ := (1+|ν|)⁻¹

theorem pulse_budget (ν t : ℝ) : |ν| * ‖hoppingPulse ν t‖ ≤ 2 := by
  by_cases hν : ν=0
  · simp [hν]
  have hn := abs_pos.mpr hν
  rw [hopping_pulse_formula hν,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_div_cancel₀ _ hn.ne']
  exact (norm_sub_le _ _).trans (by rw [opening_fourier_wave_norm,norm_one]; norm_num)

theorem pulse_decay {T t : ℝ} (ht : t ∈ Icc 0 T) (ν : ℝ) :
    ‖hoppingPulse ν t‖ ≤ (T+2)*scalarWidth ν := by
  have hf := hopping_pulse_norm ν t
  rw [abs_of_nonneg ht.1] at hf
  rw [scalarWidth,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith [pulse_budget ν t,ht.2]

theorem pulse_joint : Measurable (fun z : ℝ × ℝ => hoppingPulse z.1 z.2) := by
  have he : (fun z : ℝ × ℝ => hoppingPulse z.1 z.2) =
      fun z => if z.1=0 then (z.2:ℂ)
        else (openingFourierWave z.1 z.2-1)/(Complex.I*z.1) := by
    funext z
    split_ifs with h
    · rw [h,hopping_pulse_zero]
    exact hopping_pulse_formula h _
  rw [he]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ ?_
  · fun_prop
  unfold openingFourierWave
  fun_prop

abbrev Kind := OrderedPhotonKind
def timeCost (b : Kind) (ν : ℝ) : ℝ :=
  match b with
  | .coulomb => scalarWidth ν
  | .transverse => 1

def markFactor (a : ℝ) (b : Kind) (ν t : ℝ) (p : K) : ℂ :=
  (exp (-(a*‖p‖)):ℂ) * match b with
    | .transverse => openingFourierWave ν t
    | .coulomb => (‖p‖:ℂ) * hoppingPulse ν t

def endCost (a : ℝ) (b : Kind) (ν : ℝ) (p : K) := exp (-(a/2*‖p‖))*timeCost b ν

theorem time_pos (b : Kind) (ν : ℝ) : 0 < timeCost b ν := by
  cases b <;> simp only [timeCost,scalarWidth] <;> positivity

theorem end_pos (a : ℝ) (b : Kind) (ν : ℝ) (p : K) : 0 < endCost a b ν p :=
  mul_pos (exp_pos _) (time_pos _ _)

theorem factor_norm {T t : ℝ} (h : t ∈ Icc 0 T) (a : ℝ) (b : Kind)
    (ν : ℝ) (p : K) :
    ‖markFactor a b ν t p‖ ≤ exp (-(a*‖p‖)) * ((1+‖p‖)*((T+2)*timeCost b ν)) := by
  have ht := h.1.trans h.2
  unfold markFactor
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  cases b with
  | transverse =>
    simp only [opening_fourier_wave_norm,timeCost,mul_one]
    nlinarith [norm_nonneg p]
  | coulomb =>
    simp only [norm_mul,Complex.norm_real,norm_norm,timeCost]
    exact mul_le_mul (by linarith) (pulse_decay h ν) (norm_nonneg _) (by positivity)

theorem factor_uniform {a T : ℝ} (ha : 0<a) (ht : 0≤T) :
    ∃ C : ℝ,0<C ∧ ∀ (b : Kind) (ν : ℝ) (p : K) (t : ℝ),t ∈ Icc 0 T →
      (1+‖p‖)*‖markFactor a b ν t p‖ ≤ C*endCost a b ν p := by
  obtain ⟨C,hC,h⟩ := temporal_loss ha 2
  refine ⟨C*(T+2),by positivity,fun b ν p t he => ?_⟩
  have hh := mul_le_mul_of_nonneg_right (h ‖p‖ (norm_nonneg _))
    (mul_nonneg (show 0≤T+2 by positivity) (time_pos b ν).le)
  refine (mul_le_mul_of_nonneg_left (factor_norm he a b ν p) (by positivity)).trans ?_
  unfold endCost
  convert hh using 1 <;> ring

theorem pulse_at {Y : Type} [MeasurableSpace Y] {u t : Y → ℝ}
    (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun y => hoppingPulse (u y) (t y)) := by
  simpa only [Function.comp_def] using pulse_joint.comp (hu.prodMk ht)

end UV.FixedShell

end

/-! Uniform jet bounds on the closed chart, including its boundary at spatial infinity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

def rim : Set Z := Icc (0:ℝ) 1 ×ˢ Metric.sphere (0:K) 1

theorem rim_inside : rim ⊆ outside := by
  intro z hz
  have h : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
  exact norm_pos_iff.mp (h.symm ▸ (by norm_num : (0:ℝ) < 1) : 0 < ‖z.2‖)

theorem finite_shell_bound (m : ℝ) {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, j ≤ n → ∀ z ∈ rim,
      ‖iteratedFDerivWithin ℝ j (shell m τ) outside z‖ ≤ C := by
  have hc : IsCompact rim := isCompact_Icc.prod (isCompact_sphere _ _)
  have hn (j : ℕ) := hc.exists_bound_of_continuousOn
    (((shell_smooth m hτ).continuousOn_iteratedFDerivWithin
      (m := j) (by exact_mod_cast le_top) outside_open.uniqueDiffOn).mono rim_inside)
  induction n with
  | zero =>
    obtain ⟨C,hC⟩ := hn 0
    refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun j hj z hz => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact (hC z hz).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨C,hC,hd⟩ := ih
    obtain ⟨D,hD⟩ := hn (n+1)
    refine ⟨max C D,hC.trans_le (le_max_left _ _),fun j hj z hz => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hs
    · exact (hD z hz).trans (le_max_right _ _)
    · exact (hd j (by omega) z hz).trans (le_max_left _ _)

def planeMap (s : ℝ) : K →L[ℝ] Z := s • ContinuousLinearMap.inr ℝ ℝ K

theorem planeMap_apply (s : ℝ) (k : K) : planeMap s k = (0,s • k) := by
  simp [planeMap]

theorem zoom_smooth (s : ℝ) : ContDiff ℝ ∞ (zoom s) :=
  contDiff_const.prodMk (contDiff_const.smul contDiff_id)

theorem zoom_d (s : ℝ) : fderiv ℝ (zoom s) = fun _ => planeMap s := by
  have he : zoom s = fun k => (s,(0:K)) + planeMap s k := by
    funext k
    rw [planeMap_apply]
    simp [zoom]
  rw [he]
  funext k
  exact (((planeMap s).hasFDerivAt).const_add _).fderiv

theorem zoom_bound {s : ℝ} (hs : 0≤s) (k : K) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (zoom s) k‖ ≤ s^i := by
  obtain _|j := i
  · omega
  rw [←norm_iteratedFDeriv_fderiv,zoom_d]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_one]
    refine ContinuousLinearMap.opNorm_le_bound _ hs (fun x => ?_)
    simp [planeMap_apply,Prod.norm_def,norm_smul,Real.norm_of_nonneg hs,
      mul_nonneg hs (norm_nonneg x)]
  | succ j =>
    rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    exact pow_nonneg hs _

end UV.FixedShell

end

/-! Exact derivative rescaling. Estimates of different orders follow from the same smooth chart, without a cut in the reciprocal lattice. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

theorem all_orders (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem zoom_to {s : ℝ} (hs : 0<s) :
    MapsTo (zoom s) ({0}ᶜ : Set K) outside := by
  intro k hk
  exact smul_ne_zero hs.ne' (show k ≠ 0 from hk)

theorem zoom_ext {k : K} (hk : 1 ≤ ‖k‖) :
    zoom ‖k‖⁻¹ k ∈ rim := by
  have h : 0 < ‖k‖ := zero_lt_one.trans_le hk
  refine ⟨⟨(inv_pos.mpr h).le,inv_le_one_of_one_le₀ hk⟩,?_⟩
  simp [zoom,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,h.ne']

theorem kinetic_rescale {m τ s : ℝ} (hm : 0<m) (hτ : 0<τ) (hs : 0<s)
    (k : K) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shell m τ ∘ zoom s) k‖ =
      Real.sqrt s * ‖iteratedFDeriv ℝ n (repairKineticRoot m τ) k‖ := by
  have ha : shell m τ ∘ zoom s = Real.sqrt s • repairKineticRoot m τ := funext (shell_zoom hm hτ hs)
  rw [ha,iteratedFDeriv_const_smul_apply
    ((repair_kinetic_root_contDiff hm hτ).of_le (all_orders n)).contDiffAt,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem high_kinetic {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ k : K, 1 ≤ ‖k‖ →
      Real.sqrt ‖k‖⁻¹ * ‖iteratedFDeriv ℝ n (repairKineticRoot m τ) k‖ ≤ C * (‖k‖⁻¹)^n := by
  obtain ⟨C,hC,hd⟩ := finite_shell_bound m hτ n
  refine ⟨(n.factorial:ℝ)*C,by positivity,fun k hk => ?_⟩
  let s := ‖k‖⁻¹
  have hn : 0 < ‖k‖ := zero_lt_one.trans_le hk
  have hs : 0 < s := inv_pos.mpr hn
  have hx : k ∈ ({0}ᶜ : Set K) := norm_pos_iff.mp hn
  have ho : UniqueDiffOn ℝ ({0}ᶜ : Set K) := isClosed_singleton.isOpen_compl.uniqueDiffOn
  have hm' : ContDiff ℝ ∞ (shell m τ ∘ zoom s) := by
    have he : shell m τ ∘ zoom s = fun y => Real.sqrt s * repairKineticRoot m τ y :=
      funext (shell_zoom hm hτ hs)
    rw [he]
    exact contDiff_const.mul (repair_kinetic_root_contDiff hm hτ)
  have hu (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (zoom s) ({0}ᶜ : Set K) k‖ ≤ s^i := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ho
      ((zoom_smooth s).of_le (all_orders i)).contDiffAt hx]
    exact zoom_bound hs.le k i hi
  have ht := norm_iteratedFDerivWithin_comp_le (shell_smooth m hτ)
    (zoom_smooth s).contDiffOn (all_orders n) outside_open.uniqueDiffOn ho (zoom_to hs)
    hx (fun i hi => hd i hi (zoom s k) (zoom_ext hk)) hu
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho
    (hm'.of_le (all_orders n)).contDiffAt hx,kinetic_rescale hm hτ hs] at ht
  exact ht

end UV.FixedShell

end

/-! Order bounds in the exact bracket ⟨k⟩ = √(1 + |k|²). The constants cover the origin and the entire exterior. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

def bracket (k : K) := Real.sqrt (1+‖k‖^2)

theorem one_bracket (k : K) : 1 ≤ bracket k := by
  unfold bracket
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖k‖])

theorem norm_bracket (k : K) : ‖k‖ ≤ bracket k := by
  unfold bracket
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem bracket_le (k : K) : bracket k ≤ 1+‖k‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg k]⟩

theorem root_bracket (k : K) : 1 ≤ Real.sqrt (bracket k) :=
  Real.one_le_sqrt.mpr (one_bracket k)

theorem exterior {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : K, 1 ≤ ‖k‖ →
      ‖iteratedFDeriv ℝ n (repairKineticRoot m τ) k‖ * bracket k ^ n ≤
        B * Real.sqrt (bracket k) := by
  obtain ⟨C,hC,hd⟩ := high_kinetic hm hτ n
  refine ⟨C*2^n,by positivity,fun k hk => ?_⟩
  have h := hd k hk
  rw [Real.sqrt_inv,inv_mul_le_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hk))] at h
  have hu : ‖k‖⁻¹ * bracket k ≤ 2 := by
    rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hk)]
    linarith [bracket_le k]
  have hp := zero_lt_one.trans_le (one_bracket k)
  calc
    _ ≤ Real.sqrt ‖k‖ * (C * (‖k‖⁻¹)^n) * bracket k^n :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)
    _ = C*(‖k‖⁻¹ * bracket k)^n * Real.sqrt ‖k‖ := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu n) hC.le)
      (Real.sqrt_le_sqrt (norm_bracket k)) (by positivity) (by positivity)

theorem symbol_order {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : K,
      ‖iteratedFDeriv ℝ n (repairKineticRoot m τ) k‖ * bracket k ^ n ≤
        B * Real.sqrt (bracket k) := by
  obtain ⟨C,hC,hd⟩ := exterior hm hτ n
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:K) 1).exists_bound_of_continuousOn
    ((repair_kinetic_root_contDiff hm hτ).continuous_iteratedFDeriv (all_orders n)).continuousOn
  let B := max C (D*2^n)
  have hp : 0 < B := hC.trans_le (le_max_left _ _)
  refine ⟨B,hp,fun k => ?_⟩
  rcases le_total 1 ‖k‖ with hk|hk
  · exact (hd k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hu := hD k (by simpa [Metric.mem_closedBall] using hk)
  have hb : bracket k ≤ 2 := by linarith [bracket_le k]
  calc
    _ ≤ D*2^n := mul_le_mul hu
      (pow_le_pow_left₀ (zero_le_one.trans (one_bracket k)) hb n)
      (pow_nonneg (zero_le_one.trans (one_bracket k)) _) ((norm_nonneg _).trans hu)
    _ ≤ B := le_max_right _ _
    _ ≤ _ := le_mul_of_one_le_right hp.le (root_bracket k)

end UV.FixedShell

end

/-! Uniform bounds on kinetic contacts with their two transported factors at different momenta. Each spatial polarization is a unit vector in the fixed plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

theorem shift_ratio (x y : K) :
    Real.sqrt (bracket x) ≤ (2+‖x-y‖)*Real.sqrt (bracket y) := by
  have hh : bracket x ≤ (2+‖x-y‖)*bracket y := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    nlinarith [one_bracket y,bracket_le x,norm_bracket y,
      mul_le_mul_of_nonneg_left (one_bracket y) (norm_nonneg (x-y))]
  refine (Real.sqrt_le_sqrt hh).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg (x-y)]⟩) (sqrt_nonneg _)

abbrev Directions (n : ℕ) := Fin n → UnitVector Spatial

def mark {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K → E) {n : ℕ} (u : Directions n) (k : K) : E :=
  iteratedFDeriv ℝ n f k (fun j => (u j).val)

theorem mark_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K → E) {n : ℕ} (u : Directions n) (k : K) :
    ‖mark f u k‖ ≤ ‖iteratedFDeriv ℝ n f k‖ := by
  have h := (iteratedFDeriv ℝ n f k).le_opNorm (fun j => (u j).val)
  have hu (j : Fin n) : ‖(u j).val‖ = 1 := (u j).property
  simpa only [hu,Finset.prod_const_one,mul_one,mark] using h

abbrev lmark (m τ : ℝ) {n : ℕ} (u : Directions n) := mark (repairKineticRoot m τ) u

theorem root_mark {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions n) (k : K),
      ‖lmark m τ u k‖ ≤ C*Real.sqrt (bracket k) ∧
      (0<n → ‖lmark m τ u k‖*Real.sqrt (bracket k) ≤ C) := by
  obtain ⟨C,hC,he⟩ := symbol_order hm hτ n
  refine ⟨C,hC,fun u k => ?_⟩
  have hk := one_bracket k
  have hb := zero_lt_one.trans_le hk
  have h := (mul_le_mul_of_nonneg_right (mark_norm (repairKineticRoot m τ) u k)
    (pow_nonneg hb.le n)).trans (he k)
  refine ⟨(le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hk)).trans h,fun hn => ?_⟩
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hb)
  rw [mul_assoc,←sq,Real.sq_sqrt hb.le]
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hk hn.ne') (norm_nonneg _)).trans h

theorem pair_right {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (i j : ℕ) (hj : 0<j) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions i) (v : Directions j) (x y : K),
    ‖lmark m τ u x‖ * ‖lmark m τ v y‖ ≤ C*(2+‖x-y‖) := by
  obtain ⟨B,hB,hu⟩ := root_mark hm hτ i
  obtain ⟨D,hD,hv⟩ := root_mark hm hτ j
  refine ⟨B*D,by positivity,fun u v x y => ?_⟩
  have he := (hu u x).1.trans (mul_le_mul_of_nonneg_left (shift_ratio x y) hB.le)
  calc
    _ ≤ B*((2+‖x-y‖)*Real.sqrt (bracket y))*‖lmark m τ v y‖ :=
      mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = B*(‖lmark m τ v y‖*Real.sqrt (bracket y))*(2+‖x-y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hv v y).2 hj) hB.le) (by positivity)

theorem kinetic_contact {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (i j : ℕ) (hij : 0 < i+j) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions i) (v : Directions j) (x y k : K),
    ‖lmark m τ u (k+x)‖ * ‖lmark m τ v (k+y)‖ ≤ C*(2+‖x-y‖) := by
  by_cases hj : 0<j
  · obtain ⟨C,hC,h⟩ := pair_right hm hτ i j hj
    exact ⟨C,hC,fun u v x y k => by simpa only [add_sub_add_left_eq_sub] using h u v (k+x) (k+y)⟩
  obtain ⟨C,hC,h⟩ := pair_right hm hτ j i (by omega)
  refine ⟨C,hC,fun u v x y k => ?_⟩
  rw [mul_comm,norm_sub_rev]
  simpa only [add_sub_add_left_eq_sub] using h v u (k+y) (k+x)

end UV.FixedShell

end

/-! The heat-damped Clifford vector differentiated on a Wilson chord. All orders retain a Gaussian with half the original lapse. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

def vhop (g τ : ℝ) (k : K) : K := twoBandSpatialHop g (Real.sqrt τ) k • k

theorem vhop_apply {τ : ℝ} (hτ : 0<τ) (g : ℝ) (x : K) :
    vhop g τ x = (g*attenuation τ x) • x := by
  simp only [vhop,twoBandSpatialHop,attenuation,sq_sqrt hτ.le,neg_mul]

theorem vhop_smooth (g τ : ℝ) : ContDiff ℝ ∞ (vhop g τ) :=
  (twoBand_gaussian_hop_smooth g _).smul contDiff_id

theorem index_derivative (n : ℕ) (x : K) :
    ‖iteratedFDeriv ℝ n (id : K → K) x‖ ≤ 1+‖x‖ := by
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero,id]; linarith
  | succ i =>
    have he : fderiv ℝ (id : K → K) = fun _ => ContinuousLinearMap.id ℝ K :=
      funext fun x => (hasFDerivAt_id x).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he]
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_).trans
        (le_add_of_nonneg_right (norm_nonneg _))
      intro y
      simp
    | succ i =>
      rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      positivity

theorem heating {τ : ℝ} (hτ : 0<τ) (g : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : K,
      ‖iteratedFDeriv ℝ n (twoBandSpatialHop g (sqrt τ)) k‖*(1+‖k‖) ≤
        C * exp (-(τ/2*‖k‖^2)) := by
  obtain ⟨C,hC,hh⟩ := gaussian_loss hτ (n+1)
  let A := |g| * n.factorial*(1+2*τ)^n
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A*C,by positivity,fun k => ?_⟩
  have h := twoBand_gaussian_hop_derivative_norm g (sqrt τ) n k
  rw [sq_sqrt hτ.le,mul_pow] at h
  refine (mul_le_mul_of_nonneg_right h (show 0≤1+‖k‖ by positivity)).trans ?_
  calc
    _ = A*((1+‖k‖)^(n+1)*exp (-(τ*‖k‖^2))) := by unfold A; rw [pow_succ]; ring
    _ ≤ _ := by rw [mul_assoc A C]; exact mul_le_mul_of_nonneg_left (hh ‖k‖ (norm_nonneg k)) ha

theorem hop_derivatives {τ : ℝ} (hτ : 0<τ) (g : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ k : K,
      ‖iteratedFDeriv ℝ n (vhop g τ) k‖ ≤ B * exp (-(τ/2*‖k‖^2)) := by
  choose C hc using fun i => heating hτ g i
  refine ⟨∑ i ∈ Finset.range (n+1),(n.choose i:ℝ)*C i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hc i).1),fun k => ?_⟩
  have h := norm_iteratedFDeriv_smul_le (twoBand_gaussian_hop_smooth g (sqrt τ))
    (contDiff_id (E := K)) k (all_orders n)
  refine h.trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (index_derivative _ k) (norm_nonneg _)).trans ((hc i).2 k)

end UV.FixedShell

end

/-! Absolute reciprocal sums for the marked vector hop, uniform in its real translation. No truncation of the reciprocal fibre. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

abbrev Site := OrderedHopWinding

theorem translated_gaussian {δ : Fin 3 → ℝ} (hδ : ∀ i,0<δ i) {τ : ℝ} (hτ : 0<τ) :
    ∃ D : ℝ, 0≤D ∧ ∀ y : K,
      let G := fun k : Site => exp (-(τ/2*‖orderedTorusMomentum δ k+y‖^2))
      Summable G ∧ (∑' k,G k) ≤ D := by
  obtain ⟨D,hD,he⟩ := ordered_torus_gaussian_shift hδ (half_pos hτ)
  refine ⟨D,hD,fun y => ?_⟩
  simpa only [mul_one,neg_mul,sqrt_one,inv_one,one_pow] using he 1 zero_lt_one le_rfl y

def hopMark (g τ : ℝ) {n : ℕ} (u : Directions n) (y : K) (δ : Fin 3 → ℝ) (k : Site) :=
  mark (vhop g τ) u (orderedTorusMomentum δ k+y)

theorem hop_sum {δ : Fin 3 → ℝ} (hδ : ∀ i,0<δ i) {τ : ℝ} (hτ : 0<τ)
    (g : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : Directions n) (y : K),
      Summable (fun k => ‖hopMark g τ u y δ k‖) ∧
      (∑' k, ‖hopMark g τ u y δ k‖) ≤ C := by
  obtain ⟨D,hD,he⟩ := translated_gaussian hδ hτ
  obtain ⟨B,hB,hh⟩ := hop_derivatives hτ g n
  refine ⟨B*D,by positivity,fun u y => ?_⟩
  obtain ⟨hs,hg⟩ := he y
  have hp (k : Site) := (mark_norm (vhop g τ) u (orderedTorusMomentum δ k+y)).trans (hh _)
  have hi := (hs.mul_left B).of_nonneg_of_le (fun k => norm_nonneg _) hp
  refine ⟨hi,(hi.tsum_le_tsum hp (hs.mul_left B)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hg hB

theorem hop_square_sum {δ : Fin 3 → ℝ} (hδ : ∀ i,0<δ i) {τ : ℝ} (hτ : 0<τ)
    (g : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : Directions n) (y : K),
      Summable (fun k => ‖hopMark g τ u y δ k‖^2) ∧
      (∑' k, ‖hopMark g τ u y δ k‖^2) ≤ C := by
  obtain ⟨D,hD,he⟩ := hop_sum hδ hτ g n
  refine ⟨D^2,sq_nonneg _,fun u y => ?_⟩
  obtain ⟨hs,h⟩ := he u y
  have hp (k : Site) : ‖hopMark g τ u y δ k‖^2 ≤ D*‖hopMark g τ u y δ k‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((hs.le_tsum k fun _ _ => norm_nonneg _).trans h)
      (norm_nonneg _)
  have hi := (hs.mul_left D).of_nonneg_of_le (fun _ => sq_nonneg _) hp
  refine ⟨hi,(hi.tsum_le_tsum hp (hs.mul_left D)).trans ?_⟩
  rw [tsum_mul_left,sq]
  exact mul_le_mul_of_nonneg_left h hD

end UV.FixedShell

end

/-! All the labels on one straight lifted chord. The real interpolation parameters are independent for different insertions. Polarizations are unit vectors in the fixed spatial plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Leg (X : Type) [MeasurableSpace X] where
  kind : Kind
  mode : X → Site
  measurable : Measurable mode
  momentum : Site → K
  direction : Site → UnitVector Spatial
  aligned : ∀ j,kind = .coulomb → momentum j = ‖momentum j‖ • (direction j).val
  transverse : ∀ j,kind = .transverse → ⟪momentum j,(direction j).val⟫ = 0
  freq : X → ℝ
  freq_meas : Measurable freq
  fraction : X → ℝ
  fraction_meas : Measurable fraction
  inside : ∀ x, fraction x ∈ Icc 0 1

variable {X : Type} [MeasurableSpace X] {n : ℕ}
abbrev Chord (X : Type) [MeasurableSpace X] (n : ℕ) := Fin n → Leg X
def kick (d : Leg X) (x : X) := d.momentum (d.mode x)
def axis (l : Chord X n) (x : X) : Directions n := fun i => (l i).direction ((l i).mode x)
def shift (l : Chord X n) (x : X) := ∑ i,(l i).fraction x • kick (l i) x
def transfer (l : Chord X n) (x : X) := ∑ i,kick (l i) x
def size (l : Chord X n) (x : X) := ∏ i,(1+‖kick (l i) x‖)
def phases (a : ℝ) (l : Chord X n) (x : X) (t : ℝ) :=
  ∏ i,markFactor a (l i).kind ((l i).freq x) t (kick (l i) x)
def bill (a : ℝ) (l : Chord X n) (x : X) :=
  ∏ i,endCost a (l i).kind ((l i).freq x) (kick (l i) x)

theorem kick_meas (d : Leg X) : Measurable (kick d) :=
  (measurable_of_countable d.momentum).comp d.measurable

theorem shift_meas (l : Chord X n) : Measurable (shift l) :=
  Finset.measurable_fun_sum _ fun i _ => (l i).fraction_meas.smul (kick_meas _)

theorem transfer_meas (l : Chord X n) : Measurable (transfer l) :=
  Finset.measurable_fun_sum _ fun i _ => kick_meas (l i)

theorem size_one (l : Chord X n) (x : X) : 1 ≤ size l x :=
  by
    have h : (∏ _ : Fin n,(1:ℝ)) ≤ size l x :=
      Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ =>
        le_add_of_nonneg_right (norm_nonneg (kick (l i) x))
    simpa only [Finset.prod_const_one] using h

theorem bill_pos (a : ℝ) (l : Chord X n) (x : X) : 0 < bill a l x :=
  Finset.prod_pos fun i _ => end_pos a (l i).kind ((l i).freq x) (kick (l i) x)

theorem phase_meas (a : ℝ) (l : Chord X n) :
    Measurable (fun z : X × ℝ => phases a l z.1 z.2) := by
  refine Finset.measurable_fun_prod _ (fun i _ => ?_)
  have hp : Measurable (fun z : X × ℝ => kick (l i) z.1) :=
    (kick_meas (l i)).comp measurable_fst
  have hf : Measurable (fun z : X × ℝ => (l i).freq z.1) :=
    (l i).freq_meas.comp measurable_fst
  unfold markFactor
  refine Measurable.mul (by fun_prop) ?_
  cases (l i).kind with
  | transverse =>
    unfold openingFourierWave
    fun_prop
  | coulomb =>
    apply Measurable.mul
    · exact Complex.continuous_ofReal.measurable.comp hp.norm
    · exact pulse_at hf measurable_snd

theorem phase_cost {T a C : ℝ} (hb : ∀ (b : Kind) (ν : ℝ) (p : K) (t : ℝ), t ∈ Icc 0 T →
      (1+‖p‖)*‖markFactor a b ν t p‖ ≤ C*endCost a b ν p)
    (l : Chord X n) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    size l x * ‖phases a l x t‖ ≤ C^n * bill a l x := by
  rw [size,phases,norm_prod,←Finset.prod_mul_distrib]
  apply (Finset.prod_le_prod (fun i _ => mul_nonneg
    (by positivity) (norm_nonneg _)) (fun i _ => hb _ _ _ t ht)).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,bill]

end UV.FixedShell

end

/-! Spatial endpoint phases act by exact finite differences. This gives one new unit direction and a separate chord variable even on a previously differentiated symbol. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {f : K → E}

def evalAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Directions n) :
    (K[×n]→L[ℝ] E) →L[ℝ] E :=
  LinearMap.mkContinuous
    ({ toFun := fun A => A (fun i => (u i).val)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (K[×n]→L[ℝ] E) →ₗ[ℝ] E) 1 (fun A => by
      have h := A.le_opNorm (fun i => (u i).val)
      have hu (i : Fin n) : ‖(u i).val‖ = 1 := (u i).property
      simp only [hu,Finset.prod_const_one,mul_one] at h
      rw [one_mul]
      exact h)

theorem mark_cont (hf : ContDiff ℝ ∞ f) (u : Directions n) :
    Continuous (mark f u) :=
  (evalAt E u).continuous.comp (hf.continuous_iteratedFDeriv (all_orders n))

theorem mark_step (hf : ContDiff ℝ ∞ f) (u : Directions n) (v : UnitVector Spatial)
    (k : K) (r t : ℝ) :
    HasDerivAt (fun a : ℝ => mark f u (k+a • (r • v.val)))
      (r • mark f (Fin.cons v u) (k+t • (r • v.val))) t := by
  have hd := hf.differentiable_iteratedFDeriv
    (m:=n) (lt_of_lt_of_le (show (n : WithTop ℕ∞) < (↑(n+1:ℕ) : WithTop ℕ∞) by
      exact_mod_cast Nat.lt_succ_self n) (all_orders (n+1)))
  have hk : HasDerivAt (fun a : ℝ => k+a • (r • v.val)) (r • v.val) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (r • v.val)).const_add k
  have hg := (evalAt E u).hasFDerivAt.comp_hasDerivAt t
    ((hd _).hasFDerivAt.comp_hasDerivAt t hk)
  rw [map_smul,map_smul] at hg
  have he : mark f (Fin.cons v u) (k+t • (r • v.val)) =
      (evalAt E u) (fderiv ℝ (iteratedFDeriv ℝ n f) (k+t • (r • v.val)) v.val) := by
    rw [mark,iteratedFDeriv_succ_apply_left]
    simp only [Fin.cons_zero]
    rfl
  rw [he]
  exact hg

theorem endpoint_difference [CompleteSpace E] (hf : ContDiff ℝ ∞ f)
    (u : Directions n) (v : UnitVector Spatial) (k p : K) (hp : p = ‖p‖ • v.val) :
    mark f u (k+p) - mark f u k =
      ∫ t in (0:ℝ)..1, ‖p‖ • mark f (Fin.cons v u) (k+t • p) := by
  have hd (t : ℝ) : HasDerivAt (fun a : ℝ => mark f u (k+a • p))
      (‖p‖ • mark f (Fin.cons v u) (k+t • p)) t := by
    simpa only [← hp] using mark_step hf u v k ‖p‖ t
  have hc : Continuous (fun t : ℝ => ‖p‖ • mark f (Fin.cons v u) (k+t • p)) :=
    continuous_const.smul ((mark_cont hf _).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 1),one_smul,zero_smul,add_zero]

end UV.FixedShell

end

/-! Uniform momentum comparison for the two halves of the kinetic square at their common intermediate point. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {X : Type} [MeasurableSpace X] {n m : ℕ}

theorem point_meas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : K → E} (hf : ContDiff ℝ ∞ f)
    (l : Chord X n) {k : X → K} (hk : Measurable k) :
    Measurable (fun x => mark f (axis l x) (k x)) := by
  have h : Measurable (fun z : K × (Fin n → Site) =>
      mark f (fun i => (l i).direction (z.2 i)) z.1) :=
    measurable_from_prod_countable_left (fun b =>
      (mark_cont hf (fun i => (l i).direction (b i))).measurable)
  exact h.comp (hk.prodMk (measurable_pi_lambda _ fun i => (l i).measurable))

theorem large_prod (w : Fin n → ℝ) (hw : ∀ i,0≤w i) (s : Finset (Fin n)) :
    1+∑ i ∈ s,w i ≤ ∏ i ∈ s,(1+w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have h := Finset.sum_nonneg (s:=s) (fun j _ => hw j)
    nlinarith [hw i,mul_le_mul_of_nonneg_left ih (hw i)]

theorem distances (l : Chord X n) (x : X) :
    1+‖shift l x‖ ≤ size l x ∧ 1+‖shift l x - transfer l x‖ ≤ size l x := by
  have hp := large_prod (fun i => ‖kick (l i) x‖) (fun i => norm_nonneg _) Finset.univ
  have ht (i : Fin n) := (l i).inside x
  constructor
  · apply le_trans _ hp
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    rw [norm_smul,Real.norm_of_nonneg (ht i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht i).2
  unfold shift transfer
  rw [←Finset.sum_sub_distrib]
  apply le_trans _ hp
  refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [show (l i).fraction x • kick (l i) x - kick (l i) x =
      ((l i).fraction x - 1) • kick (l i) x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
    ⟨by linarith [(ht i).1],by linarith [(ht i).2]⟩)

theorem link_distance (l : Chord X n) (d : Chord X m) (x : X) (b : K) :
    2+‖(b + shift l x)-(b + transfer l x + shift d x)‖ ≤ 2*size l x*size d x := by
  rw [show (b + shift l x)-(b + transfer l x + shift d x) =
    (shift l x - transfer l x)-shift d x by abel]
  have hx := size_one l x
  have hy := size_one d x
  nlinarith [norm_sub_le (shift l x-transfer l x) (shift d x),
    (distances l x).2,(distances d x).1,mul_le_mul_of_nonneg_left hy
      (zero_le_one.trans hx),mul_le_mul_of_nonneg_right hx (zero_le_one.trans hy)]

end UV.FixedShell

end

/-! Exact spin blocks before taking the carrier inverse. The scalar c and the spatial hop are the components of a Clifford coefficient vector, not the components of a sector momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

abbrev Spin := DiracMatrix
def beta : Spin := diracSlash massAxis
def hole : Spin := projector massAxis
def particle : Spin := 1 - hole
def slabVector (x : K) : DiracMomentum := WithLp.toLp 2 (Fin.cons 0 (fun i : Fin 3 => x i))
def alpha (x : K) : Spin := diracSlash (slabVector x)

theorem clifford_norm (p : DiracMomentum) : ‖diracSlash p‖ = ‖p‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (diracSlash p)
  rw [slash_adjoint,diracSlash_sq,norm_smul,norm_one,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg (diracSlash p),norm_nonneg p]

theorem beta_norm : ‖beta‖ = 1 := by simp [beta,clifford_norm,massAxis]
theorem beta_sq : beta * beta = 1 := by simp [beta,diracSlash_sq,massAxis]

theorem alpha_norm (x : K) : ‖alpha x‖=‖x‖ := by
  rw [alpha,clifford_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp [slabVector]

theorem flip (x : K) : beta*alpha x + alpha x*beta = 0 := by
  rw [beta,alpha,wilson_slash_anticommutator]
  simp [massAxis,slabVector,PiLp.inner_apply]

theorem decouple {τ : ℝ} (hτ : 0<τ) (m g : ℝ) (k : K) :
    repairHamiltonian m τ g k = (diagonal m τ k:ℂ) • beta + alpha (vhop g τ k) := by
  have he : repairCliffordCoefficients m τ g k =
      diagonal m τ k • massAxis + slabVector (vhop g τ k) := by
    rw [vhop_apply hτ]
    ext i
    cases i using Fin.cases with
    | zero => simp [repairCliffordCoefficients,massAxis,slabVector]
    | succ i => simp [repairCliffordCoefficients,massAxis,slabVector]
  rw [repairHamiltonian,he,diracSlash_add,diracSlash_real_smul,beta,alpha]

theorem spin_pair : particle + hole = 1 := sub_add_cancel _ _
theorem hole_expr : hole = (1/2:ℂ) • (1-beta) := rfl
theorem particle_expr : particle = (1/2:ℂ) • (1+beta) := by
  rw [particle,hole_expr]
  module

theorem hole_sq : hole * hole = hole := projector_idempotent _ (by simp [massAxis])
theorem particle_sq : particle * particle = particle := by
  rw [particle,sub_mul,one_mul,mul_sub,mul_one,hole_sq]
  abel

theorem hole_particle : hole * particle = 0 := by rw [particle,mul_sub,mul_one,hole_sq,sub_self]
theorem particle_hole : particle * hole = 0 := by rw [particle,sub_mul,one_mul,hole_sq,sub_self]

theorem hole_norm : ‖hole‖ ≤ 1 := by
  rw [hole_expr,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  norm_num [beta_norm]

theorem particle_norm : ‖particle‖ ≤ 1 := by
  rw [particle_expr,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  norm_num [beta_norm]

theorem opposite (m τ g : ℝ) (k : K) :
    repairHamiltonian m τ g k * particle - hole * repairHamiltonian m τ g k =
      (diagonal m τ k:ℂ) • (1:Spin) := by
  have hInner : ⟪massAxis,repairCliffordCoefficients m τ g k⟫ = diagonal m τ k := by
    simp [massAxis,repairCliffordCoefficients,PiLp.inner_apply]
  have h := wilson_slash_anticommutator massAxis (repairCliffordCoefficients m τ g k)
  rw [hInner] at h
  rw [particle_expr,hole_expr,repairHamiltonian,beta,mul_smul_comm,
    smul_mul_assoc,mul_add,sub_mul,one_mul,mul_one]
  rw [show ((diagonal m τ k:ℝ):ℂ) • (1:Spin) =
    (1/2:ℂ) • (((2*diagonal m τ k:ℝ):ℂ) • (1:Spin)) by push_cast; module,←h]
  module

end UV.FixedShell

end

/-! The constant charged generator at one reciprocal mode, with its actual slab transfer at arbitrary hopping. The transfer length is the full slab length. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Fibre where
  m : ℝ
  τ : ℝ
  g : ℝ
  k : K
  hm : 0 < m
  ht : 0 < τ

variable (p : Fibre)

def generator := repairHamiltonian p.m p.τ p.g p.k
def freq := repairSlotEnergy p.m p.τ p.g p.k
def kinetic := diagonal p.m p.τ p.k
def mixing := alpha (vhop p.g p.τ p.k)
def evol := repairSlabTransfer p.m p.τ p.g p.k
def closing (T : ℝ) := cosh (freq p*T) + sinh (freq p*T)/freq p * kinetic p

theorem generator_split :
    generator p = (kinetic p : ℂ) • beta + mixing p := decouple p.ht _ _ _

theorem freq_pos : 0 < freq p := p.hm.trans_le (repair_slot_energy_lower p.hm p.ht.le _ _)
theorem kinetic_pos : 0 < kinetic p := p.hm.trans_le (repair_diagonal_lower p.hm p.ht.le _)
theorem generator_norm : ‖generator p‖ = freq p := clifford_norm _
theorem generator_sq : generator p * generator p = ((freq p^2:ℝ):ℂ) • (1:Spin) :=
  diracSlash_sq _

theorem evol_zero : evol p 0 = 1 := repair_slab_transfer_zero ..
theorem evol_formula (t : ℝ) : evol p t =
    (cosh (freq p*t):ℂ) • (1:Spin) - ((sinh (freq p*t)/freq p:ℝ):ℂ) • generator p := rfl

theorem evol_step (t : ℝ) :
    HasDerivAt (evol p) (-(generator p * evol p t)) t :=
  repair_slab_transfer_equation p.hm p.ht.le _ _ _

theorem evol_add (u v : ℝ) : evol p (u+v) = evol p u * evol p v := by
  have hr : (freq p:ℂ) ≠ 0 := by exact_mod_cast (freq_pos p).ne'
  rw [evol_formula,evol_formula,evol_formula,mul_add,Real.cosh_add,Real.sinh_add]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_smul,one_mul,mul_one,generator_sq]
  push_cast
  match_scalars
  all_goals field_simp
  all_goals ring

theorem evol_norm (t : ℝ) : ‖evol p t‖ ≤ exp (freq p*|t|) := by
  have hp := freq_pos p
  have h : |sinh (freq p*t)| = sinh (freq p*|t|) := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hp.le ht)),abs_of_nonneg ht]
    rw [abs_of_nonpos ht,mul_neg,Real.sinh_neg]
    have h₁ := sinh_nonneg_iff.mpr (mul_nonneg hp.le (neg_nonneg.mpr ht))
    rw [mul_neg,Real.sinh_neg] at h₁
    rw [abs_of_nonpos (neg_nonneg.mp h₁)]
  rw [evol_formula]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,norm_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (cosh_pos _).le,Real.norm_eq_abs,abs_div,abs_of_pos hp,generator_norm,
    div_mul_cancel₀ _ hp.ne',h,← Real.cosh_add_sinh]
  have hh : cosh (freq p*|t|) = cosh (freq p*t) := by
    rw [←Real.cosh_abs (freq p*t),abs_mul,abs_of_pos hp]
  rw [hh]

theorem closing_pos {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ closing p T ∧ exp (freq p*T) ≤ 2 * closing p T := by
  have hh := (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).2
  refine ⟨hh,?_⟩
  have h := mul_nonneg (div_nonneg
    (sinh_nonneg_iff.mpr (mul_nonneg (freq_pos p).le hT)) (freq_pos p).le) (kinetic_pos p).le
  rw [closing,Real.cosh_eq]
  linarith [exp_pos (-(freq p*T))]

end UV.FixedShell

end

/-! Onsite particle at the initial face and hole at the terminal face. Both branches are written in numerically stable order with a common nonzero denominator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

def ret (t s : ℝ) := (closing p T:ℂ)⁻¹ •
  (evol p (t-T) * particle * evol p (-s))
def adv (t s : ℝ) := -((closing p T:ℂ)⁻¹ •
  (evol p t * hole * evol p (T-s)))
def green (t s : ℝ) := if s≤t then ret p T t s else adv p T t s

theorem glue :
    evol p (-T) * particle + hole * evol p T = (closing p T:ℂ) • (1:Spin) := by
  have hop : generator p * particle - hole * generator p =
      (kinetic p:ℂ) • (1:Spin) := opposite ..
  rw [evol_formula,evol_formula,mul_neg,Real.cosh_neg,Real.sinh_neg,neg_div,
    sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have h : (closing p T:ℂ) • (1:Spin) =
      (cosh (freq p*T):ℂ) • (particle+hole) + ((sinh (freq p*T)/freq p:ℝ):ℂ) •
      (generator p * particle - hole * generator p) := by
    rw [hop,spin_pair,smul_smul,closing,Complex.ofReal_add,Complex.ofReal_mul,add_smul]
  rw [h,Complex.ofReal_neg]
  module

theorem jumps (hT : 0 ≤ T) (t s : ℝ) :
    ret p T t s - adv p T t s = evol p (t-s) := by
  have hc : (closing p T:ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (closing_pos p hT).1).ne'
  have he := congrArg (fun M : Spin => evol p t * M * evol p (-s)) (glue p T)
  dsimp only at he
  rw [mul_add,add_mul,←mul_assoc,←evol_add,
    mul_assoc (evol p t) (hole * evol p T),mul_assoc hole,←evol_add,←mul_assoc (evol p t) hole,
    mul_smul_comm,mul_one,smul_mul_assoc,←evol_add] at he
  rw [ret,adv,sub_neg_eq_add,←smul_add,sub_eq_add_neg t T,sub_eq_add_neg T s,
    he,inv_smul_smul₀ hc,sub_eq_add_neg]

theorem initial (s : ℝ) : particle * adv p T 0 s = 0 := by
  rw [adv,evol_zero,one_mul,mul_neg,mul_smul_comm,←mul_assoc,particle_hole,
    zero_mul,smul_zero,neg_zero]

theorem terminal (s : ℝ) : hole * ret p T T s = 0 := by
  rw [ret,sub_self,evol_zero,one_mul,mul_smul_comm,←mul_assoc,hole_particle,
    zero_mul,smul_zero]

theorem jump_diagonal (hT : 0≤T) (t : ℝ) : ret p T t t - adv p T t t = 1 := by
  rw [jumps p T hT,sub_self,evol_zero]

theorem pull_left (t u s : ℝ) :
    evol p (t-u) * ret p T u s = ret p T t s ∧
    evol p (t-u) * adv p T u s = adv p T t s := by
  have h₁ : t-u+(u-T)=t-T := by ring
  have h₂ : t-u+u=t := sub_add_cancel _ _
  constructor
  · rw [ret,ret,mul_smul_comm,←mul_assoc,←mul_assoc,←evol_add,h₁]
  · rw [adv,adv,mul_neg,mul_smul_comm,←mul_assoc,←mul_assoc,←evol_add,h₂]

end UV.FixedShell

end

/-! Uniform operator-norm bounds up to the actual endpoint faces. Both one-sided values at the discontinuity are bounded independently of momentum and hopping strength. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

scoped instance spinMeasurable : MeasurableSpace Spin := borel Spin
scoped instance spinBorel : BorelSpace Spin := ⟨rfl⟩

variable (p : Fibre) {T : ℝ}

theorem sandwich_bound (hT : 0≤T) {x y : ℝ} (h : |x|+|y| ≤ T)
    {M : Spin} (hM : ‖M‖ ≤ 1) :
    ‖(closing p T:ℂ)⁻¹ • (evol p x * M * evol p y)‖ ≤ 2 := by
  have hc := zero_lt_one.trans_le (closing_pos p hT).1
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,inv_mul_le_iff₀ hc]
  calc
    _ ≤ ‖evol p x * M‖ * ‖evol p y‖ := norm_mul_le _ _
    _ ≤ (exp (freq p*|x|)*1)*exp (freq p*|y|) :=
      mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (evol_norm p x) hM (norm_nonneg _) (exp_pos _).le))
        (evol_norm p y) (norm_nonneg _) (by positivity)
    _ ≤ exp (freq p*T) := by
      rw [mul_one,←exp_add,←mul_add]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (freq_pos p).le)
    _ ≤ _ := by rw [mul_comm (closing p T)]; exact (closing_pos p hT).2

theorem green_bound {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖green p T t s‖ ≤ 2 := by
  have hT := ht.1.trans ht.2
  unfold green
  split_ifs with h
  · refine sandwich_bound p hT ?_ particle_norm
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_neg,abs_of_nonneg hs.1]
    linarith
  rw [adv,norm_neg]
  refine sandwich_bound p hT ?_ hole_norm
  rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith

theorem green_meas (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => green p T z.1 z.2) := by
  have hu : Continuous (evol p) := continuous_iff_continuousAt.mpr
    fun x => (evol_step p x).continuousAt
  have h₁ : Continuous (fun z : ℝ × ℝ => ret p T z.1 z.2) := by unfold ret; fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ => adv p T z.1 z.2) := by unfold adv; fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    h₁.measurable h₂.measurable

end UV.FixedShell

end

/-! Differentiate inside each open time chamber, leaving the discontinuity as an explicit boundary jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

def branch (z : Bool) := if z then ret p T else adv p T

theorem slide_left (z : Bool) (t u s : ℝ) :
    evol p (t-u) * branch p T z u s = branch p T z t s := by
  cases z
  · exact (pull_left p T t u s).2
  · exact (pull_left p T t u s).1

theorem slide_right (z : Bool) (t u s : ℝ) :
    branch p T z t u * evol p (u-s) = branch p T z t s := by
  cases z
  · change adv p T t u * _ = adv p T t s
    rw [adv,adv,neg_mul,smul_mul_assoc,mul_assoc _ (evol p (T-u)),←evol_add,
      show T-u+(u-s)=T-s by ring]
  · change ret p T t u * _ = ret p T t s
    rw [ret,ret,smul_mul_assoc,mul_assoc _ (evol p (-u)),←evol_add,
      show -u+(u-s) = -s by ring]

theorem branch_first (z : Bool) (t s : ℝ) :
    HasDerivAt (fun x => branch p T z x s) (-(generator p * branch p T z t s)) t := by
  have h := ((evol_step p (t-t)).scomp (h := fun x => x-t) t ((hasDerivAt_id' t).sub_const t)).mul_const
    (branch p T z t s)
  simpa only [Function.comp_def,slide_left,sub_self,evol_zero,one_smul,mul_one,neg_mul] using h

theorem branch_second (z : Bool) (t s : ℝ) :
    HasDerivAt (fun x => branch p T z t x) (branch p T z t s * generator p) s := by
  have h := ((evol_step p (s-s)).scomp s ((hasDerivAt_id' s).const_sub s)).const_mul
    (branch p T z t s)
  simpa only [Function.comp_def,slide_right,sub_self,evol_zero,neg_smul,one_smul,
    mul_one,neg_neg] using h

theorem product_step (r : Fibre) (b d : Bool) (t s u : ℝ) :
    HasDerivAt (fun x => branch p T b t x * branch r T d x s)
      (branch p T b t u * (generator p - generator r) * branch r T d u s) u := by
  have hv := (branch_second p T b t u).fun_mul (branch_first r T d u s)
  simpa only [mul_add,add_mul,mul_assoc,mul_neg,neg_mul,sub_eq_add_neg] using hv

end UV.FixedShell

end

/-! Integrate a smooth chamber exactly. The endpoint values for the primitive are the appropriate one-sided limits, independent of the convention at a jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p r : Fibre) (T t s : ℝ)

def insertion (u : ℝ) := green p T t u * (generator p - generator r) * green r T u s
def primitive (b d : Bool) (u : ℝ) := branch p T b t u * branch r T d u s

theorem segment (b d : Bool) {a c : ℝ} (hac : a ≤ c)
    (hc : ∀ u ∈ Ioo a c, green p T t u = branch p T b t u ∧
      green r T u s = branch r T d u s) :
    IntervalIntegrable (insertion p r T t s) volume a c ∧
    (∫ u in a..c, insertion p r T t s u) =
      primitive p r T t s b d c - primitive p r T t s b d a := by
  have hi : IntervalIntegrable (insertion p r T t s) volume a c := by
    let f := fun u => branch p T b t u * (generator p - generator r) * branch r T d u s
    have hf : Continuous f :=
      ((continuous_iff_continuousAt.mpr fun u =>
        (branch_second p T b t u).continuousAt).mul continuous_const).mul
          (continuous_iff_continuousAt.mpr fun u => (branch_first r T d u s).continuousAt)
    have hfi := hf.intervalIntegrable a c (μ := volume)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hac] at hfi ⊢
    refine hfi.congr_fun (fun u hu => ?_) measurableSet_Ioo
    rw [insertion,(hc u hu).1,(hc u hu).2]
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
    (f := primitive p r T t s b d)
    (continuous_iff_continuousAt.mpr (fun u =>
      (product_step p T r b d t s u).continuousAt)).continuousOn (fun u hu => ?_) hi⟩
  rw [insertion,(hc u hu).1,(hc u hu).2]
  exact product_step p T r b d t s u

theorem at_start : primitive p r T t s true false 0 = 0 := by
  change ret p T t 0 * adv r T 0 s = 0
  rw [ret,neg_zero,evol_zero,mul_one,smul_mul_assoc,mul_assoc,initial,mul_zero,smul_zero]

theorem at_end : primitive p r T t s false true T = 0 := by
  change adv p T t T * ret r T T s = 0
  rw [adv,sub_self,evol_zero,mul_one,neg_mul,smul_mul_assoc,mul_assoc,terminal,
    mul_zero,smul_zero,neg_zero]

theorem jump_left (hT : 0≤T) (d : Bool) :
    primitive p r T t s true d t - primitive p r T t s false d t =
      branch r T d t s := by
  rw [primitive,primitive,←sub_mul]
  change (ret p T t t - adv p T t t)*_ = _
  rw [jump_diagonal p T hT,one_mul]

theorem jump_right (hT : 0≤T) (b : Bool) :
    primitive p r T t s b true s - primitive p r T t s b false s =
      branch p T b t s := by
  rw [primitive,primitive,←mul_sub]
  change _ * (ret r T s s - adv r T s s) = _
  rw [jump_diagonal r T hT,mul_one]

end UV.FixedShell

end

/-! The mixed Green resolvent identity on the full time square, including coincident vertices, without an operator-norm power series in the hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p r : Fibre) {T t s : ℝ}

theorem resolvent_identity (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    IntervalIntegrable (insertion p r T t s) volume 0 T ∧
    (∫ u in (0:ℝ)..T,insertion p r T t s u) = green r T t s - green p T t s := by
  have hT := ht.1.trans ht.2
  by_cases h : s ≤ t
  · obtain ⟨ha,ha'⟩ := segment p r T t s true false hs.1 (fun u hu => by
      simp [green,branch,hu.2.le.trans h,not_le.mpr hu.2])
    obtain ⟨hb,hb'⟩ := segment p r T t s true true h (fun u hu => by
      simp [green,branch,hu.1.le,hu.2.le])
    obtain ⟨hc,hc'⟩ := segment p r T t s false true ht.2 (fun u hu => by
      simp [green,branch,not_le.mpr hu.1,h.trans hu.1.le])
    refine ⟨(ha.trans hb).trans hc,?_⟩
    rw [←intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
      ←intervalIntegral.integral_add_adjacent_intervals ha hb,ha',hb',hc',at_start,at_end,
      green,green,if_pos h,if_pos h]
    change _ = branch r T true t s - branch p T true t s
    rw [←jump_left p r T t s hT true,←jump_right p r T t s hT true]
    abel
  have h' := le_of_not_ge h
  obtain ⟨ha,ha'⟩ := segment p r T t s true false ht.1 (fun u hu => by
    simp [green,branch,hu.2.le,not_le.mpr (hu.2.trans_le h')])
  obtain ⟨hb,hb'⟩ := segment p r T t s false false h' (fun u hu => by
    simp [green,branch,not_le.mpr hu.1,not_le.mpr hu.2])
  obtain ⟨hc,hc'⟩ := segment p r T t s false true hs.2 (fun u hu => by
    simp [green,branch,not_le.mpr (h'.trans_lt hu.1),hu.1.le])
  refine ⟨(ha.trans hb).trans hc,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
    ←intervalIntegral.integral_add_adjacent_intervals ha hb,ha',hb',hc',at_start,at_end,
    green,green,if_neg h,if_neg h]
  change _ = branch r T false t s - branch p T false t s
  rw [←jump_left p r T t s hT false,←jump_right p r T t s hT false]
  abel

def empty := {p with g := 0}

theorem unperturbed : generator (empty p) = (kinetic p:ℂ) • beta := by
  rw [generator_split,mixing]
  have he : vhop (empty p).g (empty p).τ (empty p).k = 0 := by
    rw [vhop_apply (empty p).ht]; simp [empty]
  have hn : alpha 0 = 0 := norm_eq_zero.mp (by rw [alpha_norm,norm_zero])
  rw [he,hn,add_zero]
  rfl

theorem insert_hop (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    green p T t s - green (empty p) T t s =
      -(∫ u in (0:ℝ)..T,green (empty p) T t u * mixing p * green p T u s) := by
  have h := (resolvent_identity (empty p) p ht hs).2
  have hh : generator (empty p) - generator p = -mixing p := by
    rw [unperturbed,generator_split]; abel
  simp only [insertion,hh,mul_neg,neg_mul,intervalIntegral.integral_neg] at h
  exact h.symm

end UV.FixedShell

end

/-! Sharp positive vacuum normalization at zero electric order. The empty particle–hole preparation divides out the complete number-preserving transfer. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre)

theorem frequency_gap : kinetic p ≤ freq p ∧ freq p ≤ kinetic p + ‖mixing p‖ := by
  have hc := kinetic_pos p
  constructor
  · apply (sq_le_sq₀ hc.le (freq_pos p).le).mp
    unfold freq repairSlotEnergy kinetic
    rw [repair_clifford_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [←generator_norm,generator_split]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le,beta_norm,mul_one]

theorem closing_le {T : ℝ} (hT : 0 ≤ T) :
    closing p T ≤ exp (freq p*T) := by
  rw [closing,←Real.cosh_add_sinh,add_le_add_iff_left]
  have h := div_nonneg
    (sinh_nonneg_iff.mpr (mul_nonneg (freq_pos p).le hT)) (freq_pos p).le
  exact (mul_le_mul_of_nonneg_left (frequency_gap p).1 h).trans_eq
    (div_mul_cancel₀ _ (freq_pos p).ne')

theorem closing_lower (T : ℝ) : exp (kinetic p*T) ≤ closing p T := by
  let x := kinetic p * T
  let y := freq p * T
  let r := kinetic p / freq p
  have h (u : ℝ) : exp x * (u-x+1) ≤ exp u := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-x)) (exp_pos x).le).trans_eq ?_
    rw [←exp_add,show x+(u-x) = u by ring]
  have hr : 0 ≤ r := div_nonneg (kinetic_pos p).le (freq_pos p).le
  have hb : r ≤ 1 := (div_le_one (freq_pos p)).mpr (frequency_gap p).1
  have he : r*y=x := by
    dsimp [r,y,x]
    rw [←mul_assoc,div_mul_cancel₀ _ (freq_pos p).ne']
  have hf : closing p T = ((1+r)*exp y + (1-r)*exp (-y))/2 := by
    unfold closing
    change cosh y + sinh y/freq p * kinetic p = _
    rw [Real.cosh_eq,Real.sinh_eq]
    unfold r
    ring
  rw [hf]
  have h₁ := mul_le_mul_of_nonneg_left (h y) (show 0≤1+r by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (h (-y)) (sub_nonneg.mpr hb)
  change exp x ≤ _
  linear_combination (norm := ring) h₁ / 2 + h₂ / 2 - (exp x) * he
  exact le_rfl

def slotLog (T : ℝ) := 2*(Real.log (closing p T) - kinetic p*T)

theorem log_bounds {T : ℝ} (hT : 0≤T) :
    0 ≤ slotLog p T ∧ slotLog p T ≤ 2*T*‖mixing p‖ := by
  have hd := zero_lt_one.trans_le (closing_pos p hT).1
  have h := Real.log_le_log (exp_pos _) (closing_lower p T)
  have h' := Real.log_le_log hd (closing_le p hT)
  rw [Real.log_exp] at h h'
  unfold slotLog
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right (frequency_gap p).2 hT]

theorem slot_weight {T : ℝ} (hT : 0≤T) :
    exp (slotLog p T) = (closing p T / exp (kinetic p*T))^2 := by
  rw [slotLog,two_mul,exp_add,exp_sub,exp_log (zero_lt_one.trans_le (closing_pos p hT).1),sq]

end UV.FixedShell

end

/-! The actual four-slot hole compression and its normalized determinant. The reciprocal product converges by a summable logarithm at every real pair coupling. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate


def otherAxis : Spin := euclideanGamma 1

theorem other_square : otherAxis * otherAxis = 1 := by
  simpa [otherAxis,diracSlash_single] using
    diracSlash_sq (EuclideanSpace.single 1 (1:ℝ))

theorem exchange_slots : otherAxis * particle = hole * otherAxis ∧
    otherAxis * hole = particle * otherAxis := by
  have h : beta*otherAxis + otherAxis*beta = 0 := by
    rw [beta,massAxis,diracSlash_single,otherAxis,euclideanGamma_clifford,if_neg (by decide)]
  have he := eq_neg_of_add_eq_zero_right h
  rw [particle_expr,hole_expr]
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_neg,neg_mul,
    mul_one,one_mul,he,sub_eq_add_neg,neg_neg]
  exact ⟨trivial,trivial⟩

theorem slot_det_square (z : ℂ) :
    Matrix.det (particle + z • hole)^2 = z^4 := by
  let A := particle + z • hole
  let B := hole + z • particle
  have h : otherAxis*A*otherAxis = B := by
    have he := exchange_slots
    unfold A B
    rw [mul_add,he.1,mul_smul_comm,he.2,add_mul,smul_mul_assoc,
      mul_assoc,mul_assoc particle,other_square,mul_one,mul_one]
  have hd : A.det=B.det := by
    rw [←h,Matrix.det_mul,Matrix.det_mul,mul_comm otherAxis.det, mul_assoc,←Matrix.det_mul,
      other_square,Matrix.det_one,mul_one]
  have ha : A*B=z • (1:Spin) := by
    simp only [A,B,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hole_particle,
      particle_hole,hole_sq,particle_sq,smul_zero,zero_add,add_zero,←smul_add,add_comm hole particle,spin_pair]
  change A.det^2=_
  rw [sq]
  calc
    _ = A.det * B.det := congrArg (A.det * ·) hd
    _ = _ := by rw [←Matrix.det_mul,ha,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]

theorem determinant_two (z : ℝ) (hz : 0≤z) :
    Matrix.det (particle + (z:ℂ) • hole) = (z:ℂ)^2 := by
  let w : ℂ := (sqrt z:ℂ)
  have hw : w^2 = (z:ℂ) := by unfold w; rw [←Complex.ofReal_pow,sq_sqrt hz]
  have he : particle + (z:ℂ) • hole =
      (particle + w • hole) * (particle + w • hole) := by
    rw [sq] at hw
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hole_particle,particle_hole,
      particle_sq,hole_sq,smul_zero,zero_add,add_zero,smul_smul,hw]
  rw [he,Matrix.det_mul,←sq,slot_det_square,←hw]
  ring

def compressed (p : Fibre) (T : ℝ) := particle + hole * evol p T * hole

theorem det_compressed (p : Fibre) {T : ℝ} (hT : 0≤T) :
    Matrix.det (compressed p T) = (closing p T:ℂ)^2 := by
  have h : hole * evol p T * hole = (closing p T:ℂ) • hole :=
    (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).1
  rw [compressed,h,determinant_two _ (zero_le_one.trans (closing_pos p hT).1)]

structure Model where
  m : ℝ
  τ : ℝ
  g : ℝ
  δ : Fin 3 → ℝ
  hm : 0 < m
  ht : 0 < τ
  hd : ∀ i,0<δ i

def atSite (M : Model) (j : Site) : Fibre :=
  ⟨M.m,M.τ,M.g,orderedTorusMomentum M.δ j,M.hm,M.ht⟩

theorem mix_sum (M : Model) : Summable (fun j => ‖mixing (atSite M j)‖) := by
  obtain ⟨D,_,hf⟩ := translated_gaussian M.hd M.ht
  obtain ⟨B,_,hv⟩ := hop_derivatives M.ht M.g 0
  refine ((hf 0).1.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
  rw [mixing,alpha_norm]
  simpa only [norm_iteratedFDeriv_zero,add_zero,atSite] using hv (orderedTorusMomentum M.δ j)

theorem log_summable (M : Model) {T : ℝ} (hT : 0≤T) :
    Summable (fun j => slotLog (atSite M j) T) :=
  ((mix_sum M).mul_left (2*T)).of_nonneg_of_le
    (fun j => (log_bounds (atSite M j) hT).1) (fun j => (log_bounds (atSite M j) hT).2)

def zeroChargeVacuum (M : Model) (T : ℝ) := exp (∑' j, slotLog (atSite M j) T)

theorem vacuum_product (M : Model) {T : ℝ} (hT : 0≤T) :
    1 ≤ zeroChargeVacuum M T ∧
    HasProd (fun j => (closing (atSite M j) T / exp (kinetic (atSite M j)*T))^2)
      (zeroChargeVacuum M T) := by
  refine ⟨Real.one_le_exp_iff.mpr (tsum_nonneg fun j => (log_bounds _ hT).1),?_⟩
  have h := (Real.continuous_exp.tendsto _).comp (log_summable M hT).hasSum
  change Tendsto (fun s : Finset Site => exp (∑ j ∈ s,slotLog (atSite M j) T))
    atTop (𝓝 (zeroChargeVacuum M T)) at h
  simpa only [HasProd,Real.exp_sum,slot_weight _ hT] using h

end UV.FixedShell

end

/-! The free diagonal Green kernel is one-sided in each slot. This accounts for the empty, normal-ordered preparation in the relative determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

theorem emp_kinetic : kinetic (empty p) = kinetic p := rfl
theorem emp_freq : freq (empty p) = kinetic p := by
  rw [←generator_norm,unperturbed,norm_smul,beta_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (kinetic_pos p).le]

theorem emp_closing : closing (empty p) T = exp (kinetic p*T) := by
  rw [closing,emp_freq,emp_kinetic,div_mul_cancel₀ _ (kinetic_pos p).ne',Real.cosh_add_sinh]

theorem beta_hole : beta * hole = -hole ∧ hole * beta = -hole := by
  rw [hole_expr,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,one_mul,beta_sq]
  constructor <;> module

theorem beta_particle : beta * particle = particle ∧ particle * beta = particle := by
  rw [particle_expr,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,beta_sq]
  constructor <;> module

theorem positive_slot (t : ℝ) :
    evol (empty p) t * particle = (exp (-(kinetic p*t)):ℂ) • particle ∧
    particle * evol (empty p) t = (exp (-(kinetic p*t)):ℂ) • particle := by
  rw [evol_formula,emp_freq,unperturbed,←Real.cosh_sub_sinh]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    beta_particle.1,beta_particle.2,smul_smul,←Complex.ofReal_mul,
    div_mul_cancel₀ _ (kinetic_pos p).ne',Complex.ofReal_sub,sub_smul,and_self]

theorem negative_slot (t : ℝ) :
    evol (empty p) t * hole = (exp (kinetic p*t):ℂ) • hole ∧
    hole * evol (empty p) t = (exp (kinetic p*t):ℂ) • hole := by
  rw [evol_formula,emp_freq,unperturbed,←Real.cosh_add_sinh]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    beta_hole.1,beta_hole.2,smul_smul,←Complex.ofReal_mul,
    div_mul_cancel₀ _ (kinetic_pos p).ne',Complex.ofReal_add,add_smul,smul_neg,sub_neg_eq_add,and_self]

theorem ret_free (t s : ℝ) :
    ret (empty p) T t s = (exp (-(kinetic p*(t-s))):ℂ) • particle := by
  rw [ret,emp_closing,(positive_slot p _).1,smul_mul_assoc,(positive_slot p _).2,
    smul_smul,smul_smul,←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_mul,←exp_neg,
    ←exp_add,←exp_add]
  rw [show -(kinetic p*T)+ -(kinetic p*(t-T)) + -(kinetic p*(-s)) = -(kinetic p*(t-s)) by ring]

theorem adv_free (t s : ℝ) :
    adv (empty p) T t s = -((exp (kinetic p*(t-s)):ℂ) • hole) := by
  rw [adv,emp_closing,(negative_slot p _).1,smul_mul_assoc,(negative_slot p _).2,
    smul_smul,smul_smul,←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_mul,←exp_neg,
    ←exp_add,←exp_add]
  rw [show -(kinetic p*T)+kinetic p*t+kinetic p*(T-s)=kinetic p*(t-s) by ring]

theorem free_green (t s : ℝ) : green (empty p) T t s =
    if s≤t then (exp (-(kinetic p*(t-s))):ℂ) • particle
      else -((exp (kinetic p*(t-s)):ℂ) • hole) := by
  rw [green,ret_free,adv_free]

end UV.FixedShell

end

/-! Coordinate estimates in the same spin representation. Projecting the Green kernel to entries introduces no dependence on a carrier or a photon momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

abbrev Slot := Fin 4

def readSpin (i j : Slot) : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Spin →ₗ[ℂ] ℂ)

theorem spin_read (i j : Slot) (A : Spin) : readSpin i j A = A i j := rfl

theorem spin_bound (i j : Slot) (A : Spin) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ Slot := EuclideanSpace.single j 1
  have h : ‖v‖=1 := by simp [v]
  have he := A.l2_opNorm_mulVec v
  rw [h,mul_one] at he
  refine le_trans ?_ he
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  change ‖A i j‖ ≤ ‖(A.mulVec v) i‖
  simp [v,Matrix.mulVec,dotProduct,EuclideanSpace.single_apply]

theorem alpha_cont : Continuous alpha := by
  suffices Isometry alpha from this.continuous
  refine Isometry.of_dist_eq fun x y => ?_
  have hd : slabVector (x-y) = slabVector x - slabVector y := by
    ext i
    cases i using Fin.cases <;> simp [slabVector]
  have ha : alpha x-alpha y = alpha (x-y) := by rw [alpha,alpha,alpha,hd,slash_sub]
  rw [dist_eq_norm_sub,dist_eq_norm_sub,ha,alpha_norm]

theorem phase_spin (x : K) : beta * alpha x * beta = -alpha x := by
  rw [eq_neg_of_add_eq_zero_left (flip x),neg_mul,mul_assoc,beta_sq,mul_one]

theorem off_trace (x : K) : Matrix.trace (alpha x) = 0 := slash_trace_zero _

theorem odd_zero {A : Spin} (h : beta*A*beta = -A) : A.trace = 0 := by
  have he := congrArg Matrix.trace h
  rw [Matrix.trace_neg,Matrix.trace_mul_comm,←mul_assoc,beta_sq,one_mul] at he
  linear_combination he / 2

theorem mixed_zero (p : Fibre) (T t s : ℝ) (x : K) :
    Matrix.trace (green (empty p) T t s * alpha x) = 0 := by
  have hz : (beta*alpha x).trace = 0 := by
    have he := congrArg Matrix.trace (flip x)
    rw [Matrix.trace_add,Matrix.trace_mul_comm (alpha x),Matrix.trace_zero] at he
    linear_combination he / 2
  rw [free_green]
  split_ifs
  · rw [smul_mul_assoc,particle_expr,smul_mul_assoc,add_mul,one_mul,
      Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_add,off_trace,hz]
    simp
  rw [neg_mul,smul_mul_assoc,hole_expr,smul_mul_assoc,sub_mul,one_mul,
    Matrix.trace_neg,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,off_trace,hz]
  simp

end UV.FixedShell

end

/-! Pre-insertion values for the transfer determinant. At a marked time they differ from post-insertion values by exactly the identity. The jump cancels in the relative variation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre)

def before (T t s : ℝ) := if s<t then ret p T t s else adv p T t s

theorem before_bound {T t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖before p T t s‖ ≤ 2 := by
  by_cases h : s<t
  · have hi := green_bound p ht hs
    rw [green,if_pos h.le] at hi
    rw [before,if_pos h]
    exact hi
  rw [before,if_neg h,adv,norm_neg]
  refine sandwich_bound p (ht.1.trans ht.2) ?_ hole_norm
  rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith

theorem before_meas (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => before p T z.1 z.2) := by
  have hu : Continuous (evol p) := continuous_iff_continuousAt.mpr
    fun x => (evol_step p x).continuousAt
  have h₁ : Continuous (fun z : ℝ × ℝ => ret p T z.1 z.2) := by unfold ret; fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ => adv p T z.1 z.2) := by unfold adv; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    h₁.measurable h₂.measurable

theorem before_jump {T : ℝ} (ht : 0≤T) (t s : ℝ) :
    before p T t s = green p T t s - if s=t then 1 else 0 := by
  rcases lt_trichotomy s t with h|rfl|h
  · simp [before,green,h,h.le,h.ne]
  · rw [before,if_neg (lt_irrefl _),green,if_pos le_rfl,if_pos rfl]
    rw [←jump_diagonal p T ht s]
    abel
  · simp [before,green,h.not_gt,h.not_ge,h.ne']

theorem before_difference {T t s : ℝ} (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    before p T t s - before (empty p) T t s =
      -(∫ u in (0:ℝ)..T,green (empty p) T t u * mixing p * green p T u s) := by
  rw [before_jump _ (ht.1.trans ht.2),before_jump _ (ht.1.trans ht.2),
    sub_sub_sub_cancel_right,insert_hop p ht hs]

theorem before_off {T : ℝ} (ht : 0≤T) (t : ℝ) (x : K) :
    Matrix.trace (before (empty p) T t t * alpha x) = 0 := by
  rw [before_jump _ ht,if_pos rfl,sub_mul,one_mul,Matrix.trace_sub,mixed_zero,
    off_trace,sub_zero]

def endpointGreen (pre : Bool) (T t s : ℝ) :=
  if pre then before p T t s else green p T t s

theorem endpoint_bound (pre : Bool) {T t s : ℝ} (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    ‖endpointGreen p pre T t s‖ ≤ 2 := by
  unfold endpointGreen
  split
  · exact before_bound p ht hs
  · exact green_bound p ht hs

theorem endpoint_meas (pre : Bool) (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => endpointGreen p pre T z.1 z.2) := by
  cases pre
  · exact green_meas p T
  · exact before_meas p T

end UV.FixedShell

end

/-! The two angular carrier variables of a bounded time kernel. Time runs over the physical interval with no periodic identification. Each external angular frequency runs over ℝ. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

abbrev Edge := SlabKernel.Bounded ℝ
abbrev spanTime (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

theorem time_mass {T : ℝ} (hT : 0≤T) : (spanTime T).real univ = T := by
  simp [spanTime,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hT]

def headWave (T : ℝ) (A : Edge) (u y : ℝ) :=
  ∫ x,A.val x y * openingFourierWave u x ∂spanTime T
def tailWave (T : ℝ) (A : Edge) (v x : ℝ) :=
  ∫ y,A.val x y * openingFourierWave (-v) y ∂spanTime T
def port (T : ℝ) (A : Edge) (u v : ℝ) :=
  ∫ y,headWave T A u y * openingFourierWave (-v) y ∂spanTime T

theorem wave_meas : Measurable (fun z : ℝ × ℝ => openingFourierWave z.1 z.2) := by
  unfold openingFourierWave
  fun_prop

theorem head_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => headWave T A z.1 z.2) :=
  ((A.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
    (wave_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem tail_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => tailWave T A z.1 z.2) :=
  ((A.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
    (wave_meas.comp ((measurable_fst.comp measurable_fst).neg.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem port_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => port T A z.1 z.2) :=
  (((head_meas T A).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (wave_meas.comp ((measurable_snd.comp measurable_fst).neg.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem head_bound {T : ℝ} (hT : 0≤T) (A : Edge) (u y : ℝ) :
    ‖headWave T A u y‖ ≤ A.bound*T := by
  conv_rhs => rw [←time_mass hT]
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun x => by rw [norm_mul,opening_fourier_wave_norm,mul_one]; exact A.bounded _ _

theorem tail_bound {T : ℝ} (hT : 0≤T) (A : Edge) (v x : ℝ) :
    ‖tailWave T A v x‖ ≤ A.bound*T := by
  conv_rhs => rw [←time_mass hT]
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun y => by rw [norm_mul,opening_fourier_wave_norm,mul_one]; exact A.bounded _ _

theorem port_swap (T : ℝ) (A : Edge) (u v : ℝ) :
    port T A u v = ∫ x,tailWave T A v x * openingFourierWave u x ∂spanTime T := by
  let μ := spanTime T
  have hi : Integrable (fun z : ℝ × ℝ =>
      A.val z.2 z.1 * openingFourierWave u z.2 * openingFourierWave (-v) z.1) (μ.prod μ) := by
    refine Integrable.of_bound ?_ A.bound (ae_of_all _ fun z => ?_)
    · exact (((A.measurable.comp measurable_swap).mul
        ((opening_fourier_wave_continuous u).measurable.comp measurable_snd)).mul
        ((opening_fourier_wave_continuous (-v)).measurable.comp measurable_fst)).aestronglyMeasurable
    · simp only [norm_mul,opening_fourier_wave_norm,mul_one]
      exact A.bounded _ _
  simp only [port,headWave,tailWave,←integral_mul_const]
  rw [integral_integral_swap hi]
  simp only [mul_right_comm (A.val _ _) (openingFourierWave u _)]

end UV.FixedShell

end

/-! A time-directed charged segment with the next spatial multiplier, indexed by the actual spatial and electromagnetic transfers. Incoming and outgoing times belong to one common slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open SlabKernel

structure Vertex (X : Type) [MeasurableSpace X] (T : ℝ) where
  val : X → Site → ℝ → Spin
  mass : X → Site → ℝ
  nonneg : ∀ x j,0≤mass x j
  bound : ∀ x j t,t ∈ Icc 0 T → ‖val x j t‖ ≤ mass x j
  meas : ∀ j, Measurable (fun z : X × ℝ => val z.1 j z.2)

structure Segment (X : Type) [MeasurableSpace X] (T : ℝ) where
  source : Vertex X T
  site : X → Site → Site
  site_meas : ∀ j,Measurable (fun x => site x j)
  full : Bool
  pre : Bool
  left : Slot
  right : Slot

variable {X : Type} [MeasurableSpace X] {T : ℝ} (M : Model) (D : Segment X T)

def select (M : Model) (b : Bool) (j : Site) := if b then atSite M j else empty (atSite M j)

def siteGreen (x : X) (j : Site) := endpointGreen (select M D.full (D.site x j)) D.pre T

theorem site_green (j : Site) :
    Measurable (fun z : X × ℝ × ℝ => siteGreen M D z.1 j z.2.1 z.2.2) := by
  have h : Measurable (fun z : (ℝ × ℝ) × Site =>
      endpointGreen (select M D.full z.2) D.pre T z.1.1 z.1.2) :=
    measurable_from_prod_countable_left (fun k => endpoint_meas (select M D.full k) D.pre T)
  exact h.comp (measurable_snd.prodMk ((D.site_meas j).comp measurable_fst))

def raw (x : X) (j : Site) (t s : ℝ) :=
  (siteGreen M D x j t s * D.source.val x j s) D.left D.right

theorem raw_meas (j : Site) :
    Measurable (fun z : X × ℝ × ℝ => raw M D z.1 j z.2.1 z.2.2) :=
  (readSpin D.left D.right).continuous.measurable.comp
    ((site_green M D j).mul ((D.source.meas j).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

theorem raw_norm (x : X) (j : Site) (t s : ℝ) (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    ‖raw M D x j t s‖ ≤ 2*D.source.mass x j := by
  apply (spin_bound D.left D.right _).trans
  exact (norm_mul_le _ _).trans (mul_le_mul (endpoint_bound _ _ ht hs)
    (D.source.bound x j s hs) (norm_nonneg _) (by norm_num))

open scoped Classical

def chargedEdge (x : X) (j : Site) : Edge where
  val t s := if (t,s) ∈ (Icc 0 T ×ˢ Icc 0 T) then raw M D x j t s else 0
  measurable := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_Icc.prod measurableSet_Icc
    · have h := (raw_meas M D j).comp
        ((show Measurable (fun _ : ℝ × ℝ => x) from measurable_const).prodMk measurable_id)
      simpa only [Function.comp_def] using h
  bound := 2*D.source.mass x j
  nonneg := mul_nonneg (by norm_num) (D.source.nonneg x j)
  bounded t s := by
    split_ifs with h
    · exact raw_norm M D x j t s h.1 h.2
    rw [norm_zero]; exact mul_nonneg (by norm_num) (D.source.nonneg x j)

theorem charged_meas (j : Site) :
    Measurable (fun z : X × ℝ × ℝ => (chargedEdge M D z.1 j).val z.2.1 z.2.2) :=
  by
    change Measurable (fun z : X × ℝ × ℝ => if z.2 ∈ (Icc 0 T ×ˢ Icc 0 T)
      then raw M D z.1 j z.2.1 z.2.2 else 0)
    refine Measurable.ite ?_ (raw_meas M D j) measurable_const
    exact (measurableSet_Icc.prod measurableSet_Icc).preimage measurable_snd

end UV.FixedShell

end

/-! One-dimensional angular Parseval in both orientations. The Fourier normalization is 2π per real carrier integral. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def angular (T : ℝ) (f : ℝ → ℂ) (u : ℝ) :=
  ∫ x,f x * openingFourierWave u x ∂spanTime T

theorem angular_eq {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) :
    angular T f = intervalAmplitude 0 T f := by
  funext u
  rw [intervalAmplitude,intervalIntegral.integral_of_le ht]
  rfl

theorem angular_conj (T : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    conj (angular T (fun t => conj (f t)) u) = angular T f (-u) := by
  rw [angular,angular,←integral_conj]
  simp only [map_mul,RCLike.conj_conj,opening_fourier_wave_conj]

theorem angular_square {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) (hf : Measurable f)
    (C : ℝ) (h : ∀ t, ‖f t‖ ≤ C) :
    Integrable (fun u => ‖angular T f u‖^2) ∧
      (∫ u, ‖angular T f u‖^2) = 2*π*(∫ t, ‖f t‖^2 ∂spanTime T) := by
  simpa only [angular_eq ht,spanTime,uIoc_of_le ht] using
    directed_interval_parseval 0 T f hf C h

theorem angular_reverse {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) (hf : Measurable f)
    (C : ℝ) (h : ∀ t, ‖f t‖ ≤ C) :
    Integrable (fun u => ‖angular T f (-u)‖^2) ∧
      (∫ u, ‖angular T f (-u)‖^2) = 2*π*(∫ t, ‖f t‖^2 ∂spanTime T) := by
  have hi := angular_square ht (fun t => conj (f t)) (Complex.continuous_conj.measurable.comp hf)
    C (fun t => by rw [RCLike.norm_conj]; exact h t)
  simp only [←angular_conj,RCLike.norm_conj]
  simpa only [RCLike.norm_conj] using hi

theorem wave_product {T : ℝ} (ht : 0<T) (f g : ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    (C D : ℝ) (hc : ∀ t, ‖f t‖ ≤ C) (hd : ∀ t, ‖g t‖ ≤ D) :
    Integrable (fun u => angular T f (-u)*angular T g u) ∧
      (∫ u,angular T f (-u)*angular T g u) =
      ((2*π:ℝ):ℂ)*(∫ x,f x*g x ∂spanTime T) := by
  have h := charged_seam_trace ht f g hf hg C D hc hd
  rw [angular_eq ht.le,angular_eq ht.le]
  exact ⟨h.1,h.2.1⟩

theorem port_sq (T : ℝ) (hT : 0≤T) (A : Edge) (v : ℝ) :
    Integrable (fun u => ‖port T A u v‖^2) ∧
      (∫ u,‖port T A u v‖^2) = 2*π * (∫ x,‖tailWave T A v x‖^2 ∂spanTime T) := by
  simp_rw [port_swap]
  exact angular_square hT (tailWave T A v)
    ((tail_meas T A).comp (measurable_const.prodMk measurable_id)) _ (tail_bound hT A v)

theorem port_reverse (T : ℝ) (hT : 0≤T) (A : Edge) (u : ℝ) :
    Integrable (fun v => ‖port T A u v‖^2) ∧
      (∫ v,‖port T A u v‖^2) = 2*π * (∫ y,‖headWave T A u y‖^2 ∂spanTime T) :=
  angular_reverse hT (headWave T A u)
    ((head_meas T A).comp (measurable_const.prodMk measurable_id)) _ (head_bound hT A u)

end UV.FixedShell

end

/-! Pass the two consecutive one-variable Parseval identities through their full product measures. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

theorem row_fubini {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (f : X → Y → ℝ) (g : X → ℝ)
    (hf : Measurable (fun z : X × Y => f z.1 z.2))
    (hn : ∀ x y,0≤f x y) (hg : Integrable g μ)
    (he : ∀ x, Integrable (f x) ν ∧ (∫ y,f x y ∂ν) = g x) :
    Integrable (fun z : X × Y => f z.1 z.2) (μ.prod ν) ∧
      (∫ z : X × Y,f z.1 z.2 ∂μ.prod ν) = ∫ x,g x ∂μ := by
  have hi : Integrable (fun z : X × Y => f z.1 z.2) (μ.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (he x).1,?_⟩
    simp only [Real.norm_of_nonneg (hn _ _),fun x => (he x).2]
    exact hg
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [fun x => (he x).2]

def costTime (T : ℝ) (A : Edge) (x : ℝ) := ∫ y,‖A.val x y‖^2 ∂spanTime T

theorem time_sq {T : ℝ} (hT : 0≤T) (A : Edge) :
    Integrable (costTime T A) (spanTime T) ∧
    (∫ x,costTime T A x ∂spanTime T) ≤ (A.bound*T)^2 := by
  have hf : Integrable (fun z : ℝ × ℝ => ‖A.val z.1 z.2‖^2)
      ((spanTime T).prod (spanTime T)) :=
    Integrable.of_bound (A.measurable.norm.pow_const 2).aestronglyMeasurable
      (A.bound^2) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (A.bounded _ _) 2)
  refine ⟨hf.integral_prod_left,?_⟩
  unfold costTime
  rw [←integral_prod _ hf]
  have h := integral_mono hf (integrable_const (A.bound^2))
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (A.bounded z.1 z.2) 2)
  refine h.trans_eq ?_
  rw [integral_prod _ (integrable_const _)]
  simp only [integral_const,time_mass hT,smul_eq_mul]
  ring

theorem head_hs {T : ℝ} (hT : 0≤T) (A : Edge) :
    Integrable (fun z : ℝ × ℝ => ‖tailWave T A z.2 z.1‖^2)
      ((spanTime T).prod volume) ∧
    (∫ z : ℝ × ℝ,‖tailWave T A z.2 z.1‖^2 ∂(spanTime T).prod volume) =
      2*π * (∫ x,costTime T A x ∂spanTime T) := by
  have h := row_fubini (spanTime T) volume (fun x v => ‖tailWave T A v x‖^2)
    (fun x => 2*π*costTime T A x) (((tail_meas T A).comp measurable_swap).norm.pow_const 2)
    (fun _ _ => sq_nonneg _) ((time_sq hT A).1.const_mul _)
    (fun x => angular_reverse hT (A.val x)
      (A.measurable.comp (measurable_const.prodMk measurable_id)) A.bound (A.bounded x))
  rw [integral_const_mul] at h
  exact h

end UV.FixedShell

end

/-! The Fourier edge is Hilbert–Schmidt. Its rows and columns have finite square mass at every frequency, with an integrable total on the continuous plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def portCost (T : ℝ) (A : Edge) := 2*π*(A.bound*T)

theorem portCost_nonneg {T : ℝ} (ht : 0≤T) (A : Edge) : 0 ≤ portCost T A := by
  have h := A.nonneg
  unfold portCost
  positivity

theorem port_hs {T : ℝ} (ht : 0≤T) (A : Edge) :
    Integrable (fun z : ℝ × ℝ => ‖port T A z.1 z.2‖^2) (volume.prod volume) ∧
    (∫ z : ℝ × ℝ, ‖port T A z.1 z.2‖^2 ∂volume.prod volume) ≤ portCost T A ^ 2 := by
  obtain ⟨hi,he⟩ := head_hs ht A
  have hg := hi.integral_prod_right.const_mul (2*π)
  have hb := row_fubini volume volume (fun v u => ‖port T A u v‖^2)
    (fun v => 2*π * (∫ x, ‖tailWave T A v x‖^2 ∂spanTime T))
    (((port_meas T A).comp measurable_swap).norm.pow_const 2)
    (fun _ _ => sq_nonneg _) hg (port_sq T ht A)
  refine ⟨hb.1.swap,?_⟩
  rw [←integral_prod_swap]
  refine hb.2.le.trans ?_
  dsimp only
  rw [integral_const_mul]
  have eq := (integral_prod_symm _ hi).symm.trans he
  refine (mul_le_mul_of_nonneg_left eq.le (show 0≤2*π by positivity)).trans ?_
  have hp : 0 ≤ 2*π := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (time_sq ht A).2 hp) hp).trans_eq ?_
  unfold portCost
  ring

def rowSize (T : ℝ) (A : Edge) (u : ℝ) := sqrt (∫ v, ‖port T A u v‖^2)
def colSize (T : ℝ) (A : Edge) (v : ℝ) := sqrt (∫ u, ‖port T A u v‖^2)

theorem row_meas (T : ℝ) (A : Edge) : Measurable (rowSize T A) :=
  ((port_meas T A).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.sqrt

theorem col_meas (T : ℝ) (A : Edge) : Measurable (colSize T A) :=
  (((port_meas T A).comp measurable_swap).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.sqrt

def Paid (f : ℝ → ℝ) (B : ℝ) := Measurable f ∧ (∀ x,0≤f x) ∧
  Integrable (fun x => f x^2) ∧ sqrt (∫ x, f x^2) ≤ B

theorem row_paid {T : ℝ} (ht : 0≤T) (A : Edge) : Paid (rowSize T A) (portCost T A) := by
  obtain ⟨hi,he⟩ := port_hs ht A
  refine ⟨row_meas T A,fun _ => sqrt_nonneg _,?_⟩
  have hu (u) : rowSize T A u ^2 = ∫ v, ‖port T A u v‖^2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [hu]
  rw [←integral_prod _ hi]
  exact ⟨hi.integral_prod_left,sqrt_le_iff.mpr ⟨portCost_nonneg ht _,he⟩⟩

theorem col_paid {T : ℝ} (ht : 0≤T) (A : Edge) : Paid (colSize T A) (portCost T A) := by
  obtain ⟨hi,he⟩ := port_hs ht A
  refine ⟨col_meas T A,fun _ => sqrt_nonneg _,?_⟩
  have hu (v) : colSize T A v ^2 = ∫ u, ‖port T A u v‖^2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [hu]
  rw [←integral_prod_symm _ hi]
  exact ⟨hi.integral_prod_right,sqrt_le_iff.mpr ⟨portCost_nonneg ht _,he⟩⟩

end UV.FixedShell

end

/-! Cauchy–Schwarz for a real carrier seam. The exposed end of a chain remains square-integrable after each subsequent seam. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

theorem paid_square {f : ℝ → ℝ} {B : ℝ} (h : Paid f B) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mpr ?_
  simpa only [Real.norm_of_nonneg (h.2.1 _)] using h.2.2.1

theorem paid_mul {f g : ℝ → ℝ} {B C : ℝ} (hf : Paid f B) (hg : Paid g C) :
    Integrable (fun x => f x*g x) ∧ (∫ x,f x*g x) ≤ B*C := by
  have h₁ := paid_square hf
  have h₂ := paid_square hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all volume hf.2.1) (ae_of_all volume hg.2.1)
    (by simpa using h₁) (by simpa using h₂)
  simp only [rpow_two,←sqrt_eq_rpow] at h
  exact ⟨h₁.integrable_mul h₂,h.trans (mul_le_mul hf.2.2.2 hg.2.2.2
    (sqrt_nonneg _) ((sqrt_nonneg _).trans hf.2.2.2))⟩

theorem paid_row {T : ℝ} (ht : 0≤T) (A : Edge) (u : ℝ) :
    Paid (fun v => ‖port T A u v‖) (rowSize T A u) :=
  ⟨((port_meas T A).comp (measurable_const.prodMk measurable_id)).norm,
    fun _ => norm_nonneg _,(port_reverse T ht A u).1,le_rfl⟩

theorem paid_col {T : ℝ} (ht : 0≤T) (A : Edge) (v : ℝ) :
    Paid (fun u => ‖port T A u v‖) (colSize T A v) :=
  ⟨((port_meas T A).comp (measurable_id.prodMk measurable_const)).norm,
    fun _ => norm_nonneg _,(port_sq T ht A v).1,le_rfl⟩

theorem row_col {T : ℝ} (ht : 0≤T) (A B : Edge) (u v : ℝ) :
    Integrable (fun w => port T A u w * port T B w v) ∧
    (∫ w, ‖port T A u w * port T B w v‖) ≤ rowSize T A u * colSize T B v := by
  obtain ⟨hi,h⟩ := paid_mul (paid_row ht A u) (paid_col ht B v)
  refine ⟨?_,by simpa only [norm_mul] using h⟩
  refine hi.mono' ?_ (ae_of_all _ fun w => (norm_mul _ _).le)
  exact (((port_meas T A).comp (measurable_const.prodMk measurable_id)).mul
    ((port_meas T B).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable

end UV.FixedShell

end

/-! A path of n + 1 time edges has n independent interior frequencies. The exterior frequencies remain free until the last trace. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

abbrev Wires (n : ℕ) := Fin n → ℝ
abbrev Circuit := ℕ → Edge
def rest (A : Circuit) : Circuit := fun i => A (i+1)

def cutWires (n : ℕ) : Wires (n+1) ≃ᵐ ℝ × Wires n :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0

theorem wire_law (n : ℕ) : MeasurePreserving (cutWires n) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0

theorem empty_mass : (volume : Measure (Wires 0)) univ = 1 :=
  Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))

def chain (T : ℝ) : (n : ℕ) → Circuit → ℝ → ℝ → Wires n → ℂ
  | 0,A,u,v,_ => port T (A 0) u v
  | n+1,A,u,v,w =>
    port T (A 0) u (cutWires n w).1 * chain T n (rest A) (cutWires n w).1 v (cutWires n w).2

theorem chain_meas (T : ℝ) {X : Type*} [MeasurableSpace X]
    (n : ℕ) (A : Circuit) (u v : X → ℝ) (w : X → Wires n)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => chain T n A (u x) (v x) (w x)) := by
  induction n generalizing u A with
  | zero =>
    have he := (port_meas T (A 0)).comp (hu.prodMk hv)
    simpa only [chain,Function.comp_def] using he
  | succ n ih =>
    have h := (cutWires n).measurable.comp hw
    have hq := (port_meas T (A 0)).comp (hu.prodMk h.fst)
    have he := ih (rest A) _ _ h.fst h.snd
    simpa only [chain,Function.comp_def] using hq.mul he

def interior (T : ℝ) : ℕ → Circuit → ℝ
  | 0,_ => 1
  | n+1,A => portCost T (A 1) * interior T n (rest A)

theorem interior_nonneg {T : ℝ} (ht : 0≤T) (n : ℕ) (A : Circuit) : 0 ≤ interior T n A := by
  induction n generalizing A with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (portCost_nonneg ht _) (ih _)

def chainMass (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ) :=
  ∫ w, ‖chain T n A u v w‖

theorem next_cost (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ) :
    chainMass T (n+1) A u v =
      ∫ z : ℝ × Wires n, ‖port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2‖ :=
  (wire_law n).integral_comp' (fun z => ‖port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2‖)

theorem norm_step (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ)
    (hi : ∀ x, Integrable (chain T n (rest A) x v))
    (B : ℝ) (hB : Integrable
      (fun x => ‖port T (A 0) u x‖ * chainMass T n (rest A) x v))
    (hb : (∫ x, ‖port T (A 0) u x‖ * chainMass T n (rest A) x v) ≤ B) :
    Integrable (chain T (n+1) A u v) ∧ chainMass T (n+1) A u v ≤ B := by
  let f := fun z : ℝ × Wires n => port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2
  have hm : Measurable f :=
    ((port_meas T (A 0)).comp (measurable_const.prodMk measurable_fst)).mul
      (chain_meas T n (rest A) _ _ _ measurable_fst measurable_const measurable_snd)
  have he (x : ℝ) : (∫ w : Wires n,‖f (x,w)‖) =
      ‖port T (A 0) u x‖ * chainMass T n (rest A) x v := by
    simp only [f,norm_mul,integral_const_mul,chainMass]
  have hf : Integrable f (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (hi x).const_mul (port T (A 0) u x),?_⟩
    simp_rw [he]
    exact hB
  refine ⟨(wire_law n).integrable_comp_of_integrable hf,?_⟩
  rw [next_cost]
  change (∫ z, ‖f z‖ ∂volume.prod volume) ≤ B
  rw [integral_prod _ hf.norm]
  change (∫ x,∫ w : Wires n,‖f (x,w)‖) ≤ B
  simp_rw [he]
  exact hb

end UV.FixedShell

end

/-! The full cyclic Cauchy–Schwarz bound for every length at least two. Each edge retains both its incoming and outgoing angular frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable {T : ℝ} (ht : 0≤T)

theorem mass_meas (T : ℝ) (n : ℕ) (A : Circuit) {X : Type*} [MeasurableSpace X]
    (u v : X → ℝ) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => chainMass T n A (u x) (v x)) :=
  (chain_meas T n A _ _ _ (hu.comp measurable_fst) (hv.comp measurable_fst)
    measurable_snd).norm.stronglyMeasurable.integral_prod_right'.measurable

include ht
theorem chain_estimate (n : ℕ) (A : Circuit) (u v : ℝ) :
    Integrable (chain T (n+1) A u v) ∧
    chainMass T (n+1) A u v ≤ rowSize T (A 0) u * (interior T n A * colSize T (A (n+1)) v) := by
  induction n generalizing A u with
  | zero =>
    haveI : IsProbabilityMeasure (volume : Measure (Wires 0)) := ⟨empty_mass⟩
    have h := paid_mul (paid_row ht (A 0) u) (paid_col ht (A 1) v)
    refine norm_step T 0 A u v (fun _ => integrable_const _) _ ?_ ?_
    · simpa only [chainMass,chain,rest,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,one_smul] using h.1
    · simpa only [chainMass,chain,rest,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,one_smul,
        interior,one_mul] using h.2
  | succ n ih =>
    let D := interior T n (rest A)*colSize T (A (n+1+1)) v
    have hd : 0≤D := mul_nonneg (interior_nonneg ht _ _) (sqrt_nonneg _)
    have h := paid_mul (paid_row ht (A 0) u) (row_paid ht (A 1))
    have hm := h.1.mul_const D
    have hb (x : ℝ) : ‖port T (A 0) u x‖ * chainMass T (n+1) (rest A) x v ≤
        ‖port T (A 0) u x‖ * rowSize T (A 1) x * D := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (rest A) x).2 (norm_nonneg _)
    have hi : Integrable (fun x => ‖port T (A 0) u x‖ * chainMass T (n+1) (rest A) x v) := by
      refine hm.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact ((((port_meas T (A 0)).comp (measurable_const.prodMk measurable_id)).norm).mul
          (mass_meas T _ _ id (fun _ => v) measurable_id measurable_const)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (show 0 ≤ chainMass T _ _ _ _ from integral_nonneg fun _ => norm_nonneg _))]
        exact hb x
    refine norm_step T _ A u v (fun x => (ih (rest A) x).1) _ hi
      ((integral_mono hi hm hb).trans ?_)
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right h.2 hd).trans_eq ?_
    rw [interior]
    unfold D
    ring

def loopCost (T : ℝ) (n : ℕ) (A : Circuit) :=
  portCost T (A 0) * (interior T n A * portCost T (A (n+1)))

def loopPort (T : ℝ) (n : ℕ) (A : Circuit) (z : ℝ × Wires (n+1)) :=
  chain T (n+1) A z.1 z.1 z.2

theorem cycle_estimate (n : ℕ) (A : Circuit) :
    Integrable (loopPort T n A) ∧ (∫ z, ‖loopPort T n A z‖) ≤ loopCost T n A := by
  have h := paid_mul (row_paid ht (A 0)) (col_paid ht (A (n+1)))
  have hd := interior_nonneg ht n A
  have hf := h.1.mul_const (interior T n A)
  have hb (x : ℝ) : chainMass T (n+1) A x x ≤
      rowSize T (A 0) x * colSize T (A (n+1)) x * interior T n A := by
    exact (chain_estimate ht n A x x).2.trans_eq (by ring)
  have hi : Integrable (fun x => chainMass T (n+1) A x x) := by
    refine hf.mono' (mass_meas T _ _ id id measurable_id measurable_id).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ chainMass T _ _ _ _ from integral_nonneg fun _ => norm_nonneg _)]
    exact hb x
  have hm : Measurable (loopPort T n A) :=
    chain_meas T _ A _ _ _ measurable_fst measurable_fst measurable_snd
  have hj : Integrable (loopPort T n A) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (chain_estimate ht n A x x).1,hi⟩
  refine ⟨hj,?_⟩
  change (∫ z,‖loopPort T n A z‖ ∂volume.prod volume) ≤ _
  rw [integral_prod _ hj.norm]
  refine (integral_mono hi hf hb).trans ?_
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h.2 hd).trans_eq ?_
  unfold loopCost
  ring

end UV.FixedShell

end

/-! Match composition in real carrier frequency with sewing the actual slab kernels over the physical time interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable (T : ℝ) (A B : Edge)

def combine := SlabKernel.sew (spanTime T) A B

theorem time_swap {f : ℝ → ℝ → ℂ}
    (hm : Measurable (fun z : ℝ × ℝ => f z.1 z.2))
    (C : ℝ) (hb : ∀ x y,‖f x y‖ ≤ C) :
    (∫ x,∫ y,f x y ∂spanTime T ∂spanTime T) =
    ∫ y,∫ x,f x y ∂spanTime T ∂spanTime T :=
  integral_integral_swap (Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun z => hb z.1 z.2))

theorem head_combine (u y : ℝ) :
    headWave T (combine T A B) u y =
      ∫ z,headWave T A u z * B.val z y ∂spanTime T := by
  have h := time_swap T
    (f := fun x z => A.val x z * B.val z y * openingFourierWave u x)
    ((A.measurable.mul
      (B.measurable.comp (measurable_snd.prodMk measurable_const))).mul
      ((opening_fourier_wave_continuous u).measurable.comp measurable_fst))
    (A.bound*B.bound) (fun x z => by
      rw [norm_mul,opening_fourier_wave_norm,mul_one,norm_mul]
      exact mul_le_mul (A.bounded _ _) (B.bounded _ _) (norm_nonneg _) A.nonneg)
  simp only [headWave,combine,sew,←integral_mul_const]
  rw [h]
  simp only [mul_right_comm (A.val _ _) (B.val _ _)]

theorem sew_port (ht : 0≤T) (u v : ℝ) :
    port T (combine T A B) u v =
      ∫ z,headWave T A u z * tailWave T B v z ∂spanTime T := by
  have h := time_swap T
    (f := fun y z => headWave T A u z * B.val z y * openingFourierWave (-v) y)
    ((((head_meas T A).comp (measurable_const.prodMk measurable_snd)).mul
      (B.measurable.comp measurable_swap)).mul
      ((opening_fourier_wave_continuous (-v)).measurable.comp measurable_fst))
    (A.bound*T*B.bound) (fun y z => by
      rw [norm_mul,opening_fourier_wave_norm,mul_one,norm_mul]
      exact mul_le_mul (head_bound ht A _ _) (B.bounded _ _) (norm_nonneg _) (mul_nonneg A.nonneg ht))
  simp only [port,head_combine,tailWave,←integral_mul_const,←integral_const_mul]
  rw [h]
  simp only [mul_assoc]

theorem port_seam (ht : 0<T) (u v : ℝ) :
    (∫ w, port T A u w * port T B w v) = ((2*π:ℝ):ℂ)*port T (combine T A B) u v := by
  rw [sew_port T A B ht.le]
  have he (w) : port T B w v=angular T (tailWave T B v) w := port_swap ..
  simp_rw [he]
  exact (wave_product ht (headWave T A u) (tailWave T B v)
    ((head_meas T A).comp (measurable_const.prodMk measurable_id))
    ((tail_meas T B).comp (measurable_const.prodMk measurable_id))
    _ _ (head_bound ht.le A u) (tail_bound ht.le B v)).2

end UV.FixedShell

end

/-! Trace identity with Lebesgue angular frequency. Two Hilbert–Schmidt time kernels suffice, even when the position kernels have jumps along the time diagonal. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable {T : ℝ} (A B : Edge)

theorem head_tail (T u x : ℝ) :
    headWave T A u x = conj (tailWave T (transposeConj A) u x) := by
  rw [headWave,tailWave,←integral_conj]
  simp only [transposeConj,map_mul,RCLike.conj_conj,opening_fourier_wave_conj,neg_neg]

theorem tail_L2 (ht : 0≤T) :
    MemLp (fun z : ℝ × ℝ => tailWave T A z.2 z.1) 2 ((spanTime T).prod volume) :=
  (memLp_two_iff_integrable_sq_norm
    ((tail_meas T A).comp measurable_swap).aestronglyMeasurable).mpr (head_hs ht A).1

theorem head_L2 (ht : 0≤T) :
    MemLp (fun z : ℝ × ℝ => headWave T A z.2 z.1) 2 ((spanTime T).prod volume) := by
  refine (memLp_two_iff_integrable_sq_norm
    ((head_meas T A).comp measurable_swap).aestronglyMeasurable).mpr ?_
  change Integrable (fun z : ℝ × ℝ => ‖headWave T A z.2 z.1‖^2) _
  simp only [head_tail,RCLike.norm_conj]
  exact (head_hs ht (transposeConj A)).1

theorem time_product (ht : 0<T) (x : ℝ) :
    (∫ u,headWave T A u x * tailWave T B u x) =
    ((2*π:ℝ):ℂ) * (combine T B A).val x x := by
  simp_rw [mul_comm (headWave T A _ x)]
  exact (wave_product ht (B.val x) (fun y => A.val y x)
    (B.measurable.comp (measurable_const.prodMk measurable_id))
    (A.measurable.comp (measurable_id.prodMk measurable_const))
    _ _ (B.bounded x) (fun y => A.bounded y x)).2

def diag (T : ℝ) (C : Edge) := ∫ x,C.val x x ∂spanTime T

theorem cyclic_two (T : ℝ) :
    diag T (combine T B A) = diag T (combine T A B) := by
  unfold diag combine
  simp only [sew]
  rw [time_swap T (f := fun x y => B.val x y * A.val y x)
    (B.measurable.mul (A.measurable.comp measurable_swap)) (B.bound*A.bound)
    (fun x y => (norm_mul_le _ _).trans
      (mul_le_mul (B.bounded x y) (A.bounded y x) (norm_nonneg _) B.nonneg))]
  simp only [mul_comm (B.val _ _)]

theorem port_trace (ht : 0<T) :
    (∫ u,port T (combine T A B) u u) = ((2*π:ℝ):ℂ) * diag T (combine T A B) := by
  have h := (head_L2 A ht.le).integrable_mul (tail_L2 B ht.le)
  simp_rw [sew_port T A B ht.le]
  rw [integral_integral_swap (f := fun u x => headWave T A u x * tailWave T B u x) h.swap]
  simp_rw [time_product A B ht]
  rw [integral_const_mul,←cyclic_two A B]
  rfl

end UV.FixedShell

end

/-! The absolutely integrable multi-frequency expression gives the physical closed operator trace after inserting one factor (2π)⁻¹ per independent angular frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def sewAll (T : ℝ) : ℕ → Circuit → Edge
  | 0,A => A 0
  | n+1,A => combine T (A 0) (sewAll T n (rest A))

variable {T : ℝ}

theorem fold_carrier (ht : 0≤T) (n : ℕ) (A : Circuit) (u v : ℝ) :
    (∫ w,chain T (n+1) A u v w) =
    ∫ x,port T (A 0) u x * (∫ w,chain T n (rest A) x v w) := by
  let f : ℝ × Wires n → ℂ := fun z =>
    port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2
  have h : Integrable f (volume.prod volume) :=
    ((wire_law n).integrable_comp_emb (cutWires n).measurableEmbedding).mp
      (chain_estimate ht n A u v).1
  change (∫ z,f (cutWires n z))=_
  rw [(wire_law n).integral_comp' _]
  change (∫ z,f z ∂volume.prod volume) = _
  rw [integral_prod _ h]
  simp only [f,integral_const_mul]

theorem carrier_path (ht : 0<T) (n : ℕ) (A : Circuit) (u v : ℝ) :
    (∫ w,chain T n A u v w) =
      ((2*π:ℝ):ℂ)^n * port T (sewAll T n A) u v := by
  induction n generalizing A u with
  | zero =>
    simp only [chain,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,
      one_smul,pow_zero,one_mul,sewAll]
  | succ n ih =>
    rw [fold_carrier ht.le]
    simp_rw [ih,mul_left_comm (port T (A 0) _ _) (((2*π:ℝ):ℂ)^n)]
    rw [integral_const_mul,port_seam T _ _ ht,pow_succ,sewAll,mul_assoc]

theorem carrier_closed (ht : 0<T) (n : ℕ) (A : Circuit) :
    (∫ z,loopPort T n A z) =
      ((2*π:ℝ):ℂ)^(n+2) * diag T (sewAll T (n+1) A) := by
  change (∫ z,loopPort T n A z ∂volume.prod volume) = _
  rw [integral_prod _ (cycle_estimate ht.le n A).1]
  change (∫ u,∫ w,chain T (n+1) A u u w) = _
  simp_rw [carrier_path ht,sewAll]
  rw [integral_const_mul,port_trace _ _ ht,pow_succ _ (n+1),mul_assoc]

theorem trace_sewn (T : ℝ) (n : ℕ) (A : Circuit) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (spanTime T))) :
    HasSum (fun i => inner ℂ (b i) (SlabKernel.operator (spanTime T)
        (sewAll T (n+1) A) (b i))) (diag T (sewAll T (n+1) A)) := by
  rw [sewAll,←cyclic_two]
  have h := SlabKernel.trace_pair (spanTime T) b (A 0) (sewAll T n (rest A))
  simp only [combine,sew_operator]
  exact h

end UV.FixedShell

end

/-! Absolute bounds compose across dependent amplitudes on independent integration spaces. The mass on a fibre is estimated before the outer integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {B C : ℝ}

def Absolute (μ : Measure X) (f : X → ℂ) (B : ℝ) :=
  Integrable f μ ∧ (∫ x,‖f x‖ ∂μ) ≤ B

theorem Absolute.nonneg {f : X → ℂ} (h : Absolute μ f B) : 0≤B :=
  (integral_nonneg fun _ => norm_nonneg _).trans h.2

theorem Absolute.weaken {f : X → ℂ} (h : Absolute μ f B) (he : B≤C) : Absolute μ f C :=
  ⟨h.1,h.2.trans he⟩

theorem Absolute.scale {f : X → ℂ} (h : Absolute μ f B) (c : ℂ) :
    Absolute μ (fun x => c*f x) (‖c‖*B) := by
  refine ⟨h.1.const_mul _,?_⟩
  simp only [norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)

theorem Absolute.times [SFinite μ] [SFinite ν] {f : X → ℂ} {g : Y → ℂ}
    (h : Absolute μ f B) (k : Absolute ν g C) :
    Absolute (μ.prod ν) (fun z => f z.1*g z.2) (B*C) := by
  refine ⟨h.1.mul_prod k.1,?_⟩
  simp only [norm_mul]
  rw [integral_prod_mul (fun x => ‖f x‖) (fun y => ‖g y‖)]
  exact mul_le_mul h.2 k.2 (integral_nonneg fun _ => norm_nonneg _) h.nonneg

theorem Absolute.plus {f g : X → ℂ} (h : Absolute μ f B) (k : Absolute μ g C) :
    Absolute μ (fun x => f x+g x) (B+C) := by
  refine ⟨h.1.add k.1,?_⟩
  have hu := integral_mono (h.1.add k.1).norm (h.1.norm.add k.1.norm)
    (fun x => norm_add_le (f x) (g x))
  simp only [Pi.add_apply] at hu
  rw [integral_add h.1.norm k.1.norm] at hu
  exact hu.trans (add_le_add h.2 k.2)

theorem absolute_joint [SFinite μ] [SFinite ν] {f : X × Y → ℂ}
    (hf : Measurable f) {g : X → ℝ} (hg : Integrable g μ)
    (h : ∀ x,Absolute ν (fun y => f (x,y)) (g x)) :
    Absolute (μ.prod ν) f (∫ x,g x ∂μ) := by
  let u (x : X) := ∫ y, ‖f (x,y)‖ ∂ν
  have hu : Integrable u μ := by
    refine hg.mono' hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (show 0≤u x from integral_nonneg fun _ => norm_nonneg _)]
    exact (h x).2
  have hi := (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x => (h x).1,hu⟩
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi.norm]
  exact integral_mono hu hg (fun x => (h x).2)

theorem absolute_lattice [Countable X] [MeasurableSingletonClass X] [SFinite ν]
    {f : X × Y → ℂ} (hf : Measurable f) {g : X → ℝ} (hg : Summable g)
    (h : ∀ x,Absolute ν (fun y => f (x,y)) (g x)) :
    Absolute (Measure.count.prod ν) f (∑' x,g x) := by
  have hi : Integrable g Measure.count := integrable_count_iff.mpr hg.norm
  have hr := absolute_joint hf hi h
  simpa only [integral_countable' hi,measureReal_def,Measure.count_singleton,ENNReal.toReal_one,
    one_smul] using hr

end UV.FixedShell

end

/-! Joint measurability of the charged Fourier expression. The spatial routing functions can depend on all the independent photon variables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 2800000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {T : ℝ}
    (M : Model) {Y : Type} [MeasurableSpace Y]

def track (D : ℕ → Segment X T) (x : X) (j : Site) : Circuit :=
  fun i => chargedEdge M (D i) x j

theorem edge_pull (A : X → Site → Edge)
    (ha : ∀ j, Measurable (fun z : X × ℝ × ℝ => (A z.1 j).val z.2.1 z.2.2)) {x : Y → X} {j : Y → Site} {t s : Y → ℝ}
    (hx : Measurable x) (hj : Measurable j) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun y => (A (x y) (j y)).val (t y) (s y)) := by
  have h : Measurable (fun z : (X × ℝ × ℝ) × Site =>
      (A z.1.1 z.2).val z.1.2.1 z.1.2.2) :=
    measurable_from_prod_countable_left (ha)
  exact h.comp ((hx.prodMk (ht.prodMk hs)).prodMk hj)

theorem wave_pull (T : ℝ) (A : X → Site → Edge)
    (ha : ∀ j, Measurable (fun z : X × ℝ × ℝ => (A z.1 j).val z.2.1 z.2.2)) {x : Y → X} {j : Y → Site} {u s : Y → ℝ}
    (hx : Measurable x) (hj : Measurable j) (hu : Measurable u) (hs : Measurable s) :
    Measurable (fun y => headWave T (A (x y) (j y)) (u y) (s y)) := by
  have h : Measurable (fun z : Y × ℝ =>
      (A (x z.1) (j z.1)).val z.2 (s z.1) * openingFourierWave (u z.1) z.2) := by
    apply Measurable.mul
    · exact edge_pull A ha (hx.comp measurable_fst) (hj.comp measurable_fst)
        measurable_snd (hs.comp measurable_fst)
    · unfold openingFourierWave
      fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem port_pull (T : ℝ) (A : X → Site → Edge)
    (ha : ∀ j, Measurable (fun z : X × ℝ × ℝ => (A z.1 j).val z.2.1 z.2.2)) {x : Y → X} {j : Y → Site} {u v : Y → ℝ}
    (hx : Measurable x) (hj : Measurable j) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun y => port T (A (x y) (j y)) (u y) (v y)) := by
  have h : Measurable (fun z : Y × ℝ =>
      headWave T (A (x z.1) (j z.1)) (u z.1) z.2 *
        openingFourierWave (-(v z.1)) z.2) := by
    apply Measurable.mul
    · exact wave_pull T A ha (hx.comp measurable_fst) (hj.comp measurable_fst)
        (hu.comp measurable_fst) measurable_snd
    · unfold openingFourierWave
      fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem charged_pull (d : Segment X T) {x : Y → X} {j : Y → Site} {t s : Y → ℝ}
    (hx : Measurable x) (hj : Measurable j) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun y => (chargedEdge M d (x y) (j y)).val (t y) (s y)) :=
  edge_pull (chargedEdge M d) (charged_meas M d) hx hj ht hs

theorem chain_pull (n : ℕ) (D : ℕ → Segment X T)
    {x : Y → X} {j : Y → Site} {u v : Y → ℝ} {w : Y → Wires n}
    (hx : Measurable x) (hj : Measurable j) (hu : Measurable u) (hv : Measurable v)
    (hw : Measurable w) :
    Measurable (fun y => chain T n (track M D (x y) (j y)) (u y) (v y) (w y)) := by
  induction n generalizing D u with
  | zero =>
    simpa only [chain,track] using (port_pull T (chargedEdge M (D 0)) (charged_meas M (D 0)) hx hj hu hv)
  | succ n ih =>
    have h := (cutWires n).measurable.comp hw
    have hq := port_pull T (chargedEdge M (D 0)) (charged_meas M (D 0)) hx hj hu h.fst
    have he := ih (fun i => D (i+1)) h.fst h.snd
    simpa only [chain,track,rest,Function.comp_def] using hq.mul he

abbrev TraceSpace (n : ℕ) := Site × ℝ × Wires (n+1)
abbrev traceLaw (n : ℕ) : Measure (TraceSpace n) := Measure.count.prod volume

def traceIntegrand (n : ℕ) (D : ℕ → Segment X T) (x : X) (z : TraceSpace n) :=
  loopPort T n (track M D x z.1) z.2

theorem trace_meas (n : ℕ) (D : ℕ → Segment X T) :
    Measurable (fun z : X × TraceSpace n => traceIntegrand M n D z.1 z.2) :=
  chain_pull M (n+1) D measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

end UV.FixedShell

end

/-! Lattice summability of a closed word needs a single summable segment. The summable segment may occur anywhere in the cyclic order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {T : ℝ}

def BoundedSite (d : Vertex X T) (c : X → ℝ) :=
  ∀ x j,d.mass x j ≤ c x

def SummedSite (d : Vertex X T) (c : X → ℝ) :=
  ∀ x, Summable (d.mass x) ∧ (∑' j, d.mass x j) ≤ c x

theorem SummedSite.bounded {d : Vertex X T} {c : X → ℝ} (h : SummedSite d c) :
    BoundedSite d c :=
  fun x j => ((h x).1.le_tsum j fun k _ => d.nonneg x k).trans (h x).2

theorem middle_prod (T : ℝ) (n : ℕ) (A : Circuit) :
    interior T n A = ∏ i ∈ Finset.range n, portCost T (A (i+1)) := by
  induction n generalizing A with
  | zero => simp [interior]
  | succ n ih =>
    rw [interior,ih,Finset.prod_range_succ']
    simp only [rest,zero_add,mul_comm]

theorem full_prod (T : ℝ) (n : ℕ) (A : Circuit) :
    loopCost T n A = ∏ i ∈ Finset.range (n+2),portCost T (A i) := by
  rw [loopCost,middle_prod,Finset.prod_range_succ' _ (n+1),Finset.prod_range_succ]
  simp only [mul_comm]

theorem track_prod (M : Model) (n : ℕ) (D : ℕ → Segment X T) (x : X) (j : Site) :
    loopCost T n (track M D x j) =
      (4*π*T)^(n+2) * ∏ i ∈ Finset.range (n+2),(D i).source.mass x j := by
  have he (i) : portCost T (track M D x j i) = 4*π*T * (D i).source.mass x j := by
    change 2*π*(2*(D i).source.mass x j*T) = _
    ring
  rw [full_prod]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

theorem one_summed {s : Finset ℕ} {r : ℕ} (hr : r ∈ s) (f : ℕ → Site → ℝ)
    (b : ℕ → ℝ) (hn : ∀ i ∈ s,∀ j,0 ≤ f i j)
    (h : ∀ i ∈ s,∀ j,f i j ≤ b i)
    (hs : Summable (f r) ∧ (∑' j,f r j) ≤ b r) :
    Summable (fun j => ∏ i ∈ s,f i j) ∧
    (∑' j, ∏ i ∈ s, f i j) ≤ ∏ i ∈ s,b i := by
  let C := ∏ i ∈ s.erase r,b i
  have hc : 0≤C := Finset.prod_nonneg fun i hi =>
    (hn i (Finset.mem_of_mem_erase hi) 0).trans (h i (Finset.mem_of_mem_erase hi) 0)
  have hh (j : Site) : (∏ i ∈ s, f i j) ≤ f r j*C := by
    rw [←Finset.mul_prod_erase _ _ hr]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
      (fun i hi => hn i (Finset.mem_of_mem_erase hi) j)
      (fun i hi => h i (Finset.mem_of_mem_erase hi) j)) (hn r hr j)
  have hf := (hs.1.mul_right C).of_nonneg_of_le (fun j =>
    Finset.prod_nonneg fun i hi => hn i hi j) hh
  refine ⟨hf,(hf.tsum_le_tsum hh (hs.1.mul_right C)).trans ?_⟩
  rw [tsum_mul_right,←Finset.mul_prod_erase s b hr]
  exact mul_le_mul_of_nonneg_right hs.2 hc

end UV.FixedShell

end

/-! Actual Fourier multipliers at a marked vertex. The two factors of the kinetic square see a common intermediate momentum. The complex coefficients of the Taylor expansion stay outside these multipliers. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {n m : ℕ}

structure Route (X : Type) [MeasurableSpace X] where
  offset : X → K
  meas : Measurable offset

variable (M : Model) (a : ℝ) (b : Route X)

def rootAt (l : Chord X n) (x : X) (k : K) :=
  lmark M.m M.τ (axis l x) (k + (b.offset x + shift l x))

def stepRoute (l : Chord X n) : Route X :=
  ⟨fun x => b.offset x + transfer l x,b.meas.add (transfer_meas _)⟩

def paired (l : Chord X n) (x : X) (j : Site) :=
  hopMark M.g M.τ (axis l x) (b.offset x + shift l x) M.δ j

def offVertex (l : Chord X n) (x : X) (j : Site) (t : ℝ) :=
  phases a l x t • alpha (paired M b l x j)

def squareSpin (l : Chord X n) (d : Chord X m) (x : X) (j : Site) :=
  let k := orderedTorusMomentum M.δ j
  (((rootAt M b l x k * rootAt M (stepRoute b l) d x k : ℝ):ℂ) • beta)

def onVertex (l : Chord X n) (d : Chord X m) (x : X) (j : Site) (t : ℝ) :=
  (phases a l x t * phases a d x t) • squareSpin M b l d x j

theorem root_meas (l : Chord X n) (k : K) :
    Measurable (fun x => rootAt M b l x k) :=
  point_meas (repair_kinetic_root_contDiff M.hm M.ht) l
    (measurable_const.add (b.meas.add (shift_meas l)))

theorem paired_meas (l : Chord X n) (j : Site) :
    Measurable (fun x => paired M b l x j) :=
  point_meas (vhop_smooth M.g M.τ) l
    (measurable_const.add (b.meas.add (shift_meas l)))

theorem off_meas (l : Chord X n) (j : Site) :
    Measurable (fun z : X × ℝ => offVertex M a b l z.1 j z.2) :=
  (phase_meas a l).smul
    (alpha_cont.measurable.comp ((paired_meas M b l j).comp measurable_fst))

theorem on_meas (l : Chord X n) (d : Chord X m) (j : Site) :
    Measurable (fun z : X × ℝ => onVertex M a b l d z.1 j z.2) := by
  let k := orderedTorusMomentum M.δ j
  have h := (root_meas M b l k).mul (root_meas M (stepRoute b l) d k)
  exact ((phase_meas a l).mul (phase_meas a d)).smul
    ((Complex.continuous_ofReal.measurable.comp (h.comp measurable_fst)).smul measurable_const)

theorem off_slot (l : Chord X n) (x : X) (j : Site) (T t s : ℝ) (p : Fibre) :
    Matrix.trace (green (empty p) T t s * offVertex M a b l x j s) = 0 := by
  rw [offVertex,mul_smul_comm,Matrix.trace_smul,mixed_zero,smul_zero]

end UV.FixedShell

end

/-! Produce the summable hopping vertex and the bounded kinetic vertex for all contact orders. No summability or order estimate on the vertices is an input. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {n m : ℕ} {T a : ℝ} (M : Model)
    (b : Route X)

theorem off_certificate (ht : 0≤T) (ha : 0<a) (l : Chord X n) :
    ∃ (v : Vertex X T) (B : ℝ),v.val = offVertex M a b l ∧ 0≤B ∧
      SummedSite v (fun x => B*bill a l x) := by
  obtain ⟨C,hC,hf⟩ := factor_uniform ha ht
  obtain ⟨D,hD,hg⟩ := hop_sum M.hd M.ht M.g n
  let v : Vertex X T :=
    { val := offVertex M a b l
      mass := fun x j => C^n * bill a l x * ‖paired M b l x j‖
      nonneg := fun x j => mul_nonneg (mul_nonneg (by positivity)
        (bill_pos _ _ _).le) (norm_nonneg _)
      bound := by
        intro x j t h
        rw [offVertex,norm_smul,alpha_norm]
        exact mul_le_mul_of_nonneg_right
          ((le_mul_of_one_le_left (norm_nonneg _) (size_one l x)).trans
            (phase_cost hf l x h)) (norm_nonneg _)
      meas := off_meas M a b l }
  refine ⟨v,C^n*D,rfl,by positivity,fun x => ?_⟩
  obtain ⟨hs,hu⟩ := hg (axis l x) (b.offset x+shift l x)
  change Summable (fun j => C^n*bill a l x*‖paired M b l x j‖) ∧
    (∑' j,C^n*bill a l x*‖paired M b l x j‖) ≤ C^n*D*bill a l x
  refine ⟨hs.mul_left _,?_⟩
  rw [tsum_mul_left,mul_right_comm (C^n) D]
  exact mul_le_mul_of_nonneg_left hu (mul_nonneg (by positivity) (bill_pos _ _ _).le)

theorem square_cost (n m : ℕ) (hn : 0<n+m) :
    ∃ B : ℝ, 0<B ∧ ∀ (l : Chord X n) (d : Chord X m) (x : X) (j : Site),
      ‖squareSpin M b l d x j‖ ≤ B*size l x*size d x := by
  obtain ⟨B,hB,h⟩ := kinetic_contact M.hm M.ht n m hn
  refine ⟨B*2,by positivity,fun l d x j => ?_⟩
  simp only [squareSpin,norm_smul,beta_norm,mul_one,Complex.norm_real,norm_mul]
  have he := h (axis l x) (axis d x) (b.offset x+shift l x)
    (b.offset x+transfer l x+shift d x) (orderedTorusMomentum M.δ j)
  apply he.trans
  exact (mul_le_mul_of_nonneg_left (link_distance l d x (b.offset x)) hB.le).trans_eq
    (by ring)

theorem on_certificate (ht : 0≤T) (ha : 0<a) (l : Chord X n) (d : Chord X m)
    (hn : 0<n+m) :
    ∃ (v : Vertex X T) (B : ℝ),v.val = onVertex M a b l d ∧ 0≤B ∧
      BoundedSite v (fun x => B*(bill a l x*bill a d x)) := by
  obtain ⟨C,hC,hf⟩ := factor_uniform ha ht
  obtain ⟨B,hB,h⟩ := square_cost M b n m hn
  let R := B*C^n*C^m
  have hr : 0≤R := by unfold R; positivity
  refine ⟨⟨onVertex M a b l d,fun x _ => R*(bill a l x*bill a d x),fun x _ =>
    mul_nonneg hr (mul_nonneg (bill_pos _ _ _).le (bill_pos _ _ _).le),?_,
    on_meas M a b l d⟩,R,rfl,hr,fun _ _ => le_rfl⟩
  intro x j t he
  rw [onVertex,norm_smul,norm_mul]
  have hl := zero_le_one.trans (size_one l x)
  have hd := zero_le_one.trans (size_one d x)
  calc
    _ ≤ ‖phases a l x t‖ * ‖phases a d x t‖ * (B*size l x*size d x) :=
      mul_le_mul_of_nonneg_left (h l d x j) (by positivity)
    _ = B*((size l x*‖phases a l x t‖)*(size d x*‖phases a d x t‖)) := by ring
    _ ≤ B*((C^n*bill a l x)*(C^m*bill a d x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (phase_cost hf l x he) (phase_cost hf d x he)
        (by positivity) (mul_nonneg (by positivity) (bill_pos _ _ _).le)) hB.le
    _ = _ := by unfold R; ring

end UV.FixedShell

end

/-! Smooth charged endpoints need only square-summable Fourier amplitudes. Either endpoint may have its own transfer-dependent reciprocal-lattice translation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Test where
  val : Site → ℂ
  square : Summable (fun j => ‖val j‖^2)

def Test.cost (f : Test) := ∑' j,‖f.val j‖^2

theorem Test.nonneg (f : Test) : 0≤f.cost := tsum_nonneg fun j => sq_nonneg ‖f.val j‖

def cover (f g : Test) (p q j : Site) := ‖f.val (j+p)‖^2 + ‖g.val (j+q)‖^2

theorem cover_bound (f g : Test) (p q j : Site) :
    ‖f.val (j+p)‖*‖g.val (j+q)‖ ≤ cover f g p q j := by
  unfold cover
  nlinarith [sq_nonneg (‖f.val (j+p)‖-‖g.val (j+q)‖),sq_nonneg ‖f.val (j+p)‖,
    sq_nonneg ‖g.val (j+q)‖]

theorem cover_sum (f g : Test) (p q : Site) :
    Summable (cover f g p q) ∧ (∑' j, cover f g p q j) = f.cost + g.cost := by
  have h : Summable (fun j => ‖f.val (j+p)‖^2) :=
    f.square.comp_injective (Equiv.addRight p).injective
  have k : Summable (fun j => ‖g.val (j+q)‖^2) :=
    g.square.comp_injective (Equiv.addRight q).injective
  refine ⟨h.add k, (h.tsum_add k).trans ?_⟩
  exact congrArg₂ (· + ·) ((Equiv.addRight p).tsum_eq (fun j => ‖f.val j‖^2))
    ((Equiv.addRight q).tsum_eq (fun j => ‖g.val j‖^2))

def lastVertex (X : Type) [MeasurableSpace X] (T : ℝ) : Vertex X T where
  val _ _ _ := 1
  mass _ _ := 1
  nonneg _ _ := zero_le_one
  bound _ _ _ _ := (norm_one : ‖(1:Spin)‖ = 1).le
  meas _ := measurable_const

theorem last_bound (X : Type) [MeasurableSpace X] (T : ℝ) :
    BoundedSite (lastVertex X T) (fun _ => 1) := fun _ _ => le_rfl

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

theorem absolute_finite {f : Y → ℂ} {B : ℝ} (h : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ B) : Absolute ν f (ν.real univ * B) := by
  have hi : Integrable f ν := (integrable_const B).mono' h.aestronglyMeasurable
    (ae_of_all _ hb)
  refine ⟨hi,(integral_mono hi.norm (integrable_const B) hb).trans_eq ?_⟩
  rw [integral_const,smul_eq_mul]

theorem two_tests (f g : Test) (p q : Site) {A : Site × Y → ℂ}
    (h : Measurable A) (C : ℝ) (hc : 0≤C)
    (hb : ∀ j y, ‖A (j,y)‖ ≤ ‖f.val (j+p)‖*‖g.val (j+q)‖*C) :
    Absolute (Measure.count.prod ν) A (ν.real univ*(f.cost+g.cost)*C) := by
  obtain ⟨hs,he⟩ := cover_sum f g p q
  have hm := (hs.mul_left (ν.real univ)).mul_right C
  have ha : Absolute (Measure.count.prod ν) A (∑' j,ν.real univ*cover f g p q j*C) := by
    apply absolute_lattice h hm
    intro j
    rw [mul_assoc]
    exact absolute_finite (h.comp (measurable_const.prodMk measurable_id))
      (fun y => (hb j y).trans (mul_le_mul_of_nonneg_right (cover_bound f g p q j) hc))
  rw [tsum_mul_right,tsum_mul_left,he] at ha
  exact ha

end UV.FixedShell

end

/-! Open lines between charged tests. The auxiliary finite measure may be the product of all vertex times on the slab, including the empty product. Spin indices are retained until the finite contraction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 3400000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {T : ℝ}
    {n : ℕ} (M : Model)

structure Times (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  inTime : Fin n → Y → ℝ
  outTime : Fin n → Y → ℝ
  hin : ∀ i,Measurable (inTime i)
  hout : ∀ i,Measurable (outTime i)

structure Packet (X : Type) [MeasurableSpace X] where
  test : Test
  shift : X → Site
  shift_meas : Measurable shift

variable (D : Fin n → Segment X T) (s : Times Y n) (f g : Packet X)

def runOpen (x : X) (z : Site × Y) : ℂ :=
  conj (f.test.val (z.1 + f.shift x)) * g.test.val (z.1 + g.shift x) *
  ∏ i,(chargedEdge M (D i) x z.1).val (s.inTime i z.2) (s.outTime i z.2)

theorem run_meas :
    Measurable (fun z : X × Site × Y => runOpen M D s f g z.1 z.2) := by
  have hv (h : Packet X) : Measurable (fun z : X × Site × Y =>
      h.test.val (z.2.1 + h.shift z.1)) :=
    (measurable_of_countable h.test.val).comp
      ((measurable_fst.comp measurable_snd).add (h.shift_meas.comp measurable_fst))
  refine Measurable.mul ((Complex.continuous_conj.measurable.comp (hv f)).mul (hv g)) ?_
  exact Finset.measurable_fun_prod _ fun i _ =>
    charged_pull M (D i) measurable_fst (measurable_fst.comp measurable_snd)
      ((s.hin i).comp (measurable_snd.comp measurable_snd))
      ((s.hout i).comp (measurable_snd.comp measurable_snd))

theorem run_section (x : X) : Measurable (runOpen M D s f g x) := by
  have h := (run_meas M D s f g).comp
    ((show Measurable (fun _ : Site × Y => x) from measurable_const).prodMk measurable_id)
  simpa only [Function.comp_def,id_eq] using h

theorem run_bound (c : Fin n → X → ℝ) (hc : ∀ i,BoundedSite (D i).source (c i))
    (ν : Measure Y) [IsFiniteMeasure ν] (x : X) :
    Absolute (Measure.count.prod ν) (runOpen M D s f g x)
      (ν.real univ*(f.test.cost+g.test.cost) * ∏ i,2*c i x) := by
  have hn (i : Fin n) := ((D i).source.nonneg x 0).trans (hc i x 0)
  refine two_tests (A:=runOpen M D s f g x) f.test g.test (f.shift x) (g.shift x)
    (run_section M D s f g x) _
    (Finset.prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hn i))) (fun j y => ?_)
  unfold runOpen
  rw [norm_mul,norm_mul,Complex.norm_conj,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
  intro i _
  exact ((chargedEdge M (D i) x j).bounded (s.inTime i y) (s.outTime i y)).trans
    (mul_le_mul_of_nonneg_left (hc i x j) (by norm_num))

end UV.FixedShell

end

/-! The additional spatially summable mixing in the resolvent difference is the actual unmarked pair at the translated reciprocal mode. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {T : ℝ} (M : Model)

structure Offset (X : Type) [MeasurableSpace X] where
  move : X → Site
  meas : Measurable move

def bare (b : Offset X) (x : X) (j : Site) (_ : ℝ) := mixing (atSite M (j+b.move x))

def bareVertex (T : ℝ) (b : Offset X) : Vertex X T where
  val := bare M b
  mass x j := ‖mixing (atSite M (j+b.move x))‖
  nonneg _ _ := norm_nonneg _
  bound _ _ _ _ := le_rfl
  meas j := (measurable_of_countable (fun k => mixing (atSite M (j+k)))).comp
    (b.meas.comp measurable_fst)

def bareCost := ∑' j,‖mixing (atSite M j)‖

theorem bare_sum (b : Offset X) :
    SummedSite (bareVertex M T b) (fun _ => bareCost M) := by
  intro x
  refine ⟨(mix_sum M).comp_injective (Equiv.addRight (b.move x)).injective,?_⟩
  exact ((Equiv.addRight (b.move x)).tsum_eq (fun k => ‖mixing (atSite M k)‖)).le

theorem bare_entry (b : Offset X) (x : X) (j : Site) (s : ℝ) :
    (bareVertex M T b).val x j s = mixing (atSite M (j+b.move x)) := rfl

end UV.FixedShell

end

/-! The graph alphabet consists of the kinetic square, a marked pair, the background pair inserted by the resolvent, and a final endpoint. No analytic graph hypothesis is part of the data. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

inductive Event (X : Type) [MeasurableSpace X] where
  | diagonal {i j : ℕ} (b : Route X) (l : Chord X i) (d : Chord X j) (hn : 0 < i+j)
  | pair {i : ℕ} (b : Route X) (l : Chord X i)
  | unmarked (b : Offset X)
  | endpoint

variable {X : Type} [MeasurableSpace X] (M : Model) (a : ℝ)

namespace Event

def value : Event X → X → Site → ℝ → Spin
  | .diagonal b l d _ => onVertex M a b l d
  | .pair b l => offVertex M a b l
  | .unmarked b => bare M b
  | .endpoint => fun _ _ _ => 1

def price : Event X → X → ℝ
  | .diagonal _ l d _ => fun x => bill a l x*bill a d x
  | .pair _ l => bill a l
  | .unmarked _ | .endpoint => fun _ => 1

def hop : Event X → Prop
  | .diagonal .. | .endpoint => False
  | .pair .. | .unmarked _ => True

theorem price_nonneg (e : Event X) (x : X) : 0 ≤ e.price a x := by
  cases e with
  | diagonal b l d h => exact mul_nonneg (bill_pos a l x).le (bill_pos a d x).le
  | pair b l => exact (bill_pos a l x).le
  | unmarked | endpoint => exact zero_le_one

variable {a} {T : ℝ}
theorem realize (ht : 0≤T) (ha : 0<a) (e : Event X) :
    ∃ (v : Vertex X T) (B : ℝ), v.val=e.value M a ∧ 0≤B ∧
      BoundedSite v (fun x => B*e.price a x) ∧
      (e.hop → SummedSite v (fun x => B*e.price a x)) := by
  cases e with
  | diagonal b l d h =>
    obtain ⟨v,B,hv,hB,hb⟩ := on_certificate M b ht ha l d h
    exact ⟨v,B,hv,hB,hb,fun h => False.elim h⟩
  | pair b l =>
    obtain ⟨v,B,hv,hB,hb⟩ := off_certificate M b ht ha l
    exact ⟨v,B,hv,hB,hb.bounded,fun _ => hb⟩
  | unmarked b =>
    refine ⟨bareVertex M T b,bareCost M,rfl,tsum_nonneg (fun _ => norm_nonneg _),?_⟩
    simp only [price,mul_one]
    exact ⟨(bare_sum M b).bounded,fun _ => bare_sum M b⟩
  | endpoint =>
    refine ⟨lastVertex X T,1,rfl,zero_le_one,?_,fun h => False.elim h⟩
    simp only [price,mul_one]
    exact last_bound X T

end Event

end UV.FixedShell

end

/-! A joint absolute estimate with a specified residual photon envelope. Products keep all variables in their own spaces. No use of cancellation between different terms. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {p q : X → ℝ} {A B : X → Y → ℂ} {F : X → Z → ℂ}

structure Estimate (μ : Measure Y) (A : X → Y → ℂ) (p : X → ℝ) : Prop where
  meas : Measurable (fun z : X × Y => A z.1 z.2)
  pos : ∀ x,0≤p x
  bound : ∃ C : ℝ,0≤C ∧ ∀ x,Absolute μ (A x) (C*p x)

theorem Estimate.same (h : Estimate μ A p) (e : ∀ x,p x=q x) : Estimate μ A q :=
  funext e ▸ h

theorem Estimate.plus (h : Estimate μ A p) (k : Estimate μ B p) :
    Estimate μ (fun x y => A x y + B x y) p := by
  obtain ⟨C,hc,h₁⟩ := h.bound
  obtain ⟨D,hd,h₂⟩ := k.bound
  refine ⟨h.meas.add k.meas,h.pos,C+D,by positivity,fun x => ?_⟩
  rw [add_mul]
  exact (h₁ x).plus (h₂ x)

theorem Estimate.mult [SFinite μ] [SFinite ν]
    (h : Estimate μ A p) (k : Estimate ν F q) :
    Estimate (μ.prod ν) (fun x z => A x z.1 * F x z.2) (fun x => p x*q x) := by
  obtain ⟨C,hc,h₁⟩ := h.bound
  obtain ⟨D,hd,h₂⟩ := k.bound
  refine ⟨(h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (k.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
    fun x => mul_nonneg (h.pos x) (k.pos x),C*D,by positivity,fun x => ?_⟩
  rw [mul_mul_mul_comm C D]
  exact (h₁ x).times (h₂ x)

theorem Estimate.factor (h : Estimate μ A p) {b : X → ℂ} (hm : Measurable b)
    (hq : ∀ x,0≤q x) {D : ℝ} (hd : 0≤D) (hb : ∀ x,‖b x‖ ≤ D*q x) :
    Estimate μ (fun x y => b x*A x y) (fun x => q x*p x) := by
  obtain ⟨C,hc,h₁⟩ := h.bound
  refine ⟨(hm.comp measurable_fst).mul h.meas,
    fun x => mul_nonneg (hq x) (h.pos x),D*C,by positivity,fun x => ?_⟩
  rw [mul_mul_mul_comm D C]
  exact ((h₁ x).scale (b x)).weaken
    (mul_le_mul_of_nonneg_right (hb x) (mul_nonneg hc (h.pos x)))

theorem Estimate.scale (h : Estimate μ A p) (b : ℂ) :
    Estimate μ (fun x y => b*A x y) p := by
  simpa only [one_mul] using h.factor (b:=fun _ => b) (q:=fun _ => 1) measurable_const
    (fun _ => zero_le_one) (norm_nonneg b) (fun _ => (mul_one ‖b‖).symm.le)

theorem Estimate.unit (X : Type) [MeasurableSpace X] :
    Estimate (Measure.dirac ()) (fun (_ : X) (_ : Unit) => (1:ℂ)) (fun _ => 1) := by
  refine ⟨measurable_const,fun _ => zero_le_one,1,zero_le_one,fun _ => ?_⟩
  exact ⟨integrable_const _,by simp⟩

end UV.FixedShell

end

/-! Instantiate each factor from the action with either time-side convention. The existence proof chooses only the real bounds. The charged matrix entries are pinned by an equality with the explicit value. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Parameters where
  model : Model
  a : ℝ
  T : ℝ
  ha : 0<a
  ht : 0<T

structure Reading (X : Type) [MeasurableSpace X] where
  event : Event X
  active : Bool
  pre : Bool
  translation : Offset X
  left : Slot
  right : Slot

namespace Reading
variable {X : Type} [MeasurableSpace X] (p : Parameters) (d : Reading X)

def source := (d.event.realize p.model p.ht.le p.ha).choose
def budget := (d.event.realize p.model p.ht.le p.ha).choose_spec.choose
def charge (x : X) := d.budget p * d.event.price p.a x

theorem specification :
    (d.source p).val = d.event.value p.model p.a ∧ 0≤d.budget p ∧
    BoundedSite (d.source p) (d.charge p) ∧
    (d.event.hop → SummedSite (d.source p) (d.charge p)) :=
  (d.event.realize p.model p.ht.le p.ha).choose_spec.choose_spec

def segment : Segment X p.T where
  source := d.source p
  site x j := j + d.translation.move x
  site_meas _ := measurable_const.add d.translation.meas
  full := d.active
  pre := d.pre
  left := d.left
  right := d.right

theorem entry (x : X) (j : Site) {s t : ℝ} (hs : s∈Icc 0 p.T) (ht : t∈Icc 0 p.T) :
    (chargedEdge p.model (d.segment p) x j).val t s =
      (endpointGreen (select p.model d.active (j + d.translation.move x)) d.pre p.T t s *
        d.event.value p.model p.a x j s) d.left d.right := by
  have h : (t,s) ∈ (Icc 0 p.T ×ˢ Icc 0 p.T) := ⟨ht,hs⟩
  simp only [chargedEdge,if_pos h,raw,siteGreen,segment,(d.specification p).1]

end Reading

end UV.FixedShell

end

/-! The product measure keeps the charged trace lattice index and all real carrier variables. The right side contains only the remaining photon and straight-chord costs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 3500000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {T : ℝ} (M : Model)

theorem closed_cycle (ht : 0≤T) (n : ℕ) (D : ℕ → Segment X T)
    (b : ℕ → X → ℝ) (h : ∀ i < n+2, BoundedSite (D i).source (b i))
    {r : ℕ} (hr : r < n+2) (hs : SummedSite (D r).source (b r)) (x : X) :
    Absolute (traceLaw n) (traceIntegrand M n D x)
      ((4*π*T)^(n+2) * ∏ i ∈ Finset.range (n+2),b i x) := by
  unfold traceIntegrand
  obtain ⟨hi,hu⟩ := one_summed (Finset.mem_range.mpr hr)
    (fun i => (D i).source.mass x) (fun i => b i x)
    (fun i _ => (D i).source.nonneg x)
    (fun i hi => h i (Finset.mem_range.mp hi) x) (hs x)
  have hm := (trace_meas M n D).comp
    ((show Measurable (fun _ : TraceSpace n => x) from measurable_const).prodMk measurable_id)
  simp only [Function.comp_def,id_eq,traceIntegrand] at hm
  refine (absolute_lattice hm (hi.mul_left ((4*π*T)^(n+2))) (fun j => ?_)).weaken ?_
  · change Absolute volume (loopPort T n (track M D x j)) _
    have hc : Absolute volume (loopPort T n (track M D x j))
        (loopCost T n (track M D x j)) := cycle_estimate ht n (track M D x j)
    rw [track_prod] at hc
    exact hc
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem trace_value (ht : 0<T) (n : ℕ) (D : ℕ → Segment X T)
    (x : X) (j : Site) :
    (∫ z, traceIntegrand M n D x (j,z)) = ((2*π:ℝ):ℂ)^(n+2) *
      diag T (sewAll T (n+1) (track M D x j)) := by
  unfold traceIntegrand
  exact carrier_closed ht n (track M D x j)

end UV.FixedShell

end

/-! A closed physical word at any field order. Its majorant depends only on the marks, and is uniform in every photon variable and all chord fractions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] (p : Parameters) (n : ℕ) (D : ℕ → Reading X)

def loopValue (x : X) := traceIntegrand p.model n (fun i => (D i).segment p) x

def loopPrice (x : X) := ∏ i ∈ Finset.range (n+2),(D i).event.price p.a x

theorem physical_loop {r : ℕ} (hr : r<n+2) (hh : (D r).event.hop) :
    Estimate (traceLaw n) (loopValue p n D) (loopPrice p n D) := by
  let C := (4*π*p.T)^(n+2)
  have ht := p.ht
  have hc : 0≤C := by unfold C; positivity
  refine ⟨trace_meas p.model n (fun i => (D i).segment p),
    fun x => Finset.prod_nonneg (fun i _ => (D i).event.price_nonneg p.a x),
    C*(∏ i ∈ Finset.range (n+2),(D i).budget p),
    mul_nonneg hc (Finset.prod_nonneg fun i _ => ((D i).specification p).2.1),fun x => ?_⟩
  have hu := closed_cycle p.model p.ht.le n (fun i => (D i).segment p)
    (fun i => (D i).charge p) (fun i _ => ((D i).specification p).2.2.1) hr
    (((D r).specification p).2.2.2 hh) x
  simp only [Reading.charge,Finset.prod_mul_distrib] at hu
  rw [mul_assoc]
  exact hu

end UV.FixedShell

end

/-! Open physical words, without any condition on how many pair insertions occur. This includes the zeroth order line with no interior vertices. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ} (p : Parameters)
    (D : Fin n → Reading X) (s : Times Y n) (f g : Packet X)

def pathValue (x : X) := runOpen p.model (fun i => (D i).segment p) s f g x

def pathPrice (x : X) := ∏ i,(D i).event.price p.a x

theorem physical_path (ν : Measure Y) [IsFiniteMeasure ν] :
    Estimate (Measure.count.prod ν) (pathValue p D s f g) (pathPrice p D) := by
  refine ⟨run_meas p.model (fun i => (D i).segment p) s f g,
    fun x => Finset.prod_nonneg (fun i _ => (D i).event.price_nonneg p.a x),
    ν.real univ*(f.test.cost+g.test.cost)*(∏ i,2*(D i).budget p),
    mul_nonneg (mul_nonneg measureReal_nonneg (add_nonneg f.test.nonneg g.test.nonneg))
      (Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num)
        ((D i).specification p).2.1),fun x => ?_⟩
  have hu := run_bound p.model (fun i => (D i).segment p) s f g (fun i => (D i).charge p)
    (fun i => ((D i).specification p).2.2.1) ν x
  have he (i : Fin n) : 2*(D i).charge p x =
      (2*(D i).budget p)*(D i).event.price p.a x := (mul_assoc _ _ _).symm
  simp only [he] at hu
  rw [Finset.prod_mul_distrib] at hu
  rw [mul_assoc]
  exact hu

end UV.FixedShell

end

/-! The uncompensated charged endpoint keeps its sampled scalar primitive. This factor has no extra spatial derivative. Its sign and location phases have modulus one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {A : X → Y → ℂ} {p : X → ℝ} {T a : ℝ}

def gauss (a : ℝ) (d : Leg X) (t : ℝ) (x : X) :=
  (exp (-(a*‖kick d x‖)):ℂ) * hoppingPulse (d.freq x) t

def endPrice (a : ℝ) (d : Leg X) (x : X) :=
  endCost a d.kind (d.freq x) (kick d x)

theorem gauss_meas (d : Leg X) (a t : ℝ) : Measurable (gauss a d t) := by
  have hk := (kick_meas d).norm
  unfold gauss
  apply Measurable.mul
  · fun_prop
  · exact pulse_at d.freq_meas measurable_const

theorem gauss_estimate (ha : 0<a) (d : Leg X) (hd : d.kind = .coulomb)
    {t : ℝ} (ht : t∈Icc 0 T) (x : X) :
    ‖gauss a d t x‖ ≤ (T+2)*endPrice a d x := by
  rw [gauss,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    endPrice,endCost,hd,timeCost,mul_left_comm (T+2)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (pulse_decay ht _) (norm_nonneg _) (exp_pos _).le
  nlinarith [norm_nonneg (kick d x)]

theorem attach_phase (ha : 0<a) (d : Leg X) (hd : d.kind = .coulomb)
    {t : ℝ} (ht : t∈Icc 0 T) (h : Estimate μ A p) :
    Estimate μ (fun x y => gauss a d t x*A x y) (fun x => endPrice a d x*p x) :=
  h.factor (gauss_meas d a t) (fun _ => (end_pos ..).le)
    (show 0≤T+2 by linarith [ht.1,ht.2]) (gauss_estimate ha d hd ht)

theorem attach_mask (h : Estimate μ A p) {b : X → ℂ} (hm : Measurable b)
    (hb : ∀ x,‖b x‖ ≤ 1) :
    Estimate μ (fun x y => b x*A x y) p := by
  simpa only [one_mul] using h.factor hm (q:=fun _ => 1) (fun _ => zero_le_one)
    zero_le_one (fun x => (hb x).trans_eq (one_mul _).symm)

end UV.FixedShell

end

/-! Count all the physical ends, including several insertions at a single kinetic contact and every leftover endpoint phase. Only a permutation is allowed between these ends and the Wick pairs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {X : Type} [MeasurableSpace X] {n : ℕ}

def cost (a : ℝ) (l : List (Leg X)) (x : X) :=
  (l.map (fun d => endPrice a d x)).prod

theorem cost_append (a : ℝ) (l d : List (Leg X)) (x : X) :
    cost a (l++d) x = cost a l x * cost a d x := by
  rw [cost,List.map_append,List.prod_append]; rfl

theorem cost_join (a : ℝ) (L : List (List (Leg X))) (x : X) :
    cost a L.flatten x = (L.map (fun l => cost a l x)).prod := by
  induction L with
  | nil => rfl
  | cons l L ih => rw [List.flatten_cons,cost_append,ih,List.map_cons,List.prod_cons]

theorem chord_cost (a : ℝ) (l : Chord X n) (x : X) :
    cost a (List.ofFn l) x = bill a l x := by
  rw [cost,List.map_ofFn,Fin.prod_ofFn]; rfl

def labels : Event X → List (Leg X)
  | .diagonal _ l d _ => List.ofFn l ++ List.ofFn d
  | .pair _ l => List.ofFn l
  | .unmarked _ | .endpoint => []

theorem label_cost (a : ℝ) (e : Event X) (x : X) : cost a (labels e) x = e.price a x := by
  cases e with
  | diagonal => rw [labels,cost_append,chord_cost,chord_cost,Event.price]
  | pair => rw [labels,chord_cost,Event.price]
  | unmarked | endpoint => rfl

def chainEnds (D : Fin n → Reading X) :=
  (List.ofFn (fun i => labels (D i).event)).flatten

theorem chain_cost (p : Parameters) (D : Fin n → Reading X) (x : X) :
    cost p.a (chainEnds D) x = pathPrice p D x := by
  rw [chainEnds,cost_join,List.map_ofFn,Fin.prod_ofFn,pathPrice]
  exact Finset.prod_congr rfl fun i _ => label_cost p.a (D i).event x

def loopEnds (n : ℕ) (D : ℕ → Reading X) :=
  chainEnds (fun i : Fin (n+2) => D i.val)

theorem loop_cost (p : Parameters) (n : ℕ) (D : ℕ → Reading X) (x : X) :
    cost p.a (loopEnds n D) x = loopPrice p n D x := by
  rw [loopEnds,chain_cost,pathPrice,loopPrice]
  exact Fin.prod_univ_eq_prod_range (fun i => (D i).event.price p.a x) (n+2)

theorem cost_perm (a : ℝ) {l d : List (Leg X)} (h : l.Perm d) (x : X) :
    cost a l x = cost a d x := (h.map _).prod_eq

end UV.FixedShell

end

/-! Terms of the finite electric expansion. The constructors encode the two classes of reduced words, their contacts, charge endpoint phases, balance masks, Wick products and finite spin contractions. Convergence is a conclusion for all such terms. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {X : Type} [MeasurableSpace X]

inductive Diagram (p : Parameters) : {Y : Type} → [MeasurableSpace Y] →
    Measure Y → (X → Y → ℂ) → List (Leg X) → Prop where
  | unit : Diagram p (Measure.dirac ()) (fun (_ : X) (_ : Unit) => 1) []
  | loop (n : ℕ) (D : ℕ → Reading X) {r : ℕ} (hr : r<n+2) (hh : (D r).event.hop) :
      Diagram p (traceLaw n) (loopValue p n D) (loopEnds n D)
  | path {Y : Type} [MeasurableSpace Y] {n : ℕ} (D : Fin n → Reading X)
      (s : Times Y n) (f g : Packet X) (ν : Measure Y) [IsFiniteMeasure ν] :
      Diagram p (Measure.count.prod ν) (pathValue p D s f g) (chainEnds D)
  | phase {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A l}
      (d : Leg X) (hd : d.kind = .coulomb) {t : ℝ} (ht : t∈Icc 0 p.T)
      (h : Diagram p μ A l) :
      Diagram p μ (fun x y => gauss p.a d t x*A x y) (d :: l)
  | mask {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A l}
      {b : X → ℂ} (hm : Measurable b) (hb : ∀ x,‖b x‖ ≤ 1)
      (h : Diagram p μ A l) :
      Diagram p μ (fun x y => b x*A x y) l
  | scalar {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A l}
      (z : ℂ) (h : Diagram p μ A l) : Diagram p μ (fun x y => z*A x y) l
  | append {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      {μ : Measure Y} {ν : Measure Z} [SFinite μ] [SFinite ν] {A B l d}
      (h : Diagram p μ A l) (k : Diagram p ν B d) :
      Diagram p (μ.prod ν) (fun x y => A x y.1 * B x y.2) (l++d)
  | add {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A B l}
      (h : Diagram p μ A l) (k : Diagram p μ B l) :
      Diagram p μ (fun x y => A x y + B x y) l
  | rotate {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A l d}
      (hp : List.Perm l d) (h : Diagram p μ A l) : Diagram p μ A d

theorem Diagram.estimate {p : Parameters} {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {A : X → Y → ℂ} {l} (h : Diagram p μ A l) : Estimate μ A (cost p.a l) := by
  induction h with
  | unit => exact Estimate.unit X
  | loop n D hr hh =>
    exact (physical_loop p n D hr hh).same (fun x => (loop_cost p n D x).symm)
  | path D s f g ν =>
    exact (physical_path p D s f g ν).same (fun x => (chain_cost p D x).symm)
  | phase d hd ht _ ih => exact attach_phase p.ha d hd ht ih
  | mask hm hb _ ih => exact attach_mask ih hm hb
  | scalar z _ ih => exact ih.scale z
  | append _ _ ih ik => exact (ih.mult ik).same (fun x => (cost_append p.a _ _ x).symm)
  | add _ _ ih ik => exact ih.plus ik
  | rotate hp _ ih => exact ih.same (cost_perm p.a hp)

end UV.FixedShell

end

/-! The bare transverse and instantaneous Coulomb covariances, with the harmonic mode prescribed. Two matter ends supply the exact integrable positive-width line, including both factors in the time frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

abbrev Photon := OrderedTorusTransfer
abbrev photonLaw := orderedTorusTransferMeasure

variable (M : Model) (b : Kind)

def cov (q : Photon) : ℝ :=
  if q.1 = 0 then 0 else
    match b with
    | .coulomb => (‖orderedTorusMomentum M.δ q.1‖^2)⁻¹
    | .transverse => (q.2^2+‖orderedTorusMomentum M.δ q.1‖^2)⁻¹

def matter (a : ℝ) (q : Photon) :=
  endCost a b q.2 (orderedTorusMomentum M.δ q.1)

theorem cov_nonneg (q : Photon) : 0≤cov M b q := by
  cases b <;> simp only [cov] <;> split <;> positivity

theorem cov_meas : Measurable (cov M b) := by
  refine measurable_from_prod_countable_right ?_
  intro k
  cases b <;> simp only [cov] <;> split <;> fun_prop

theorem matter_meas (a : ℝ) : Measurable (matter M b a) := by
  refine measurable_from_prod_countable_right ?_
  intro k
  cases b <;> simp only [matter,endCost,timeCost,scalarWidth] <;> fun_prop

theorem gap_size : ∃ d : ℝ,0<d ∧ ∀ i,d≤M.δ i := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ M.δ Finset.univ_nonempty
  exact ⟨M.δ i,M.hd i,fun j => h j (Finset.mem_univ _)⟩

theorem cov_bounded :
    ∃ B : ℝ,0<B ∧ ∀ q : Photon, cov M b q ≤ B := by
  obtain ⟨d,hd,hδ⟩ := gap_size M
  refine ⟨(d^2)⁻¹,by positivity,fun q => ?_⟩
  unfold cov
  split_ifs with hk
  · positivity
  have hp := ordered_torus_gap hd hδ hk
  have hn := hd.trans_le hp
  cases b <;> apply (inv_le_inv₀ (by positivity) (by positivity)).mpr <;>
    nlinarith [sq_nonneg q.2]

theorem line_exact (a : ℝ) (q : Photon) :
    cov M b q * matter M b a q ^ 2 = b.torusLine M.δ (a/2) q := by
  have he (r : ℝ) : exp (-(a/2*r))^2 = exp (-(2*(a/2)*r)) := by
    rw [sq,←exp_add]; congr 1; ring
  cases b <;>
    simp only [matter,endCost,timeCost,cov,scalarWidth,OrderedPhotonKind.torusLine,
      orderedTorusTransverse,orderedTorusCoulomb,mul_pow,he] <;>
    split_ifs <;> simp only [zero_mul,one_pow,mul_one,div_eq_mul_inv,mul_inv_rev,inv_pow] <;> ring

theorem line_finite {a : ℝ} (ha : 0<a) :
    Integrable (fun q => cov M b q * matter M b a q ^ 2) photonLaw := by
  obtain ⟨d,hd,hδ⟩ := gap_size M
  simp only [line_exact]
  exact b.torusLine_integrable hd hδ (half_pos ha)

end UV.FixedShell

end

/-! Every Wick pair may have two matter ends, one smooth photon test, or two photon tests. The proof works on the entire Fourier L² test space. The time variable of a Coulomb line is never identified with any other line. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

structure Probe where
  val : Photon → ℂ
  meas : Measurable val
  finite : Integrable (fun q => ‖val q‖^2) photonLaw

variable (M : Model) (b : Kind) (a : ℝ)

def face : Option Probe → Photon → ℝ
  | none => matter M b a
  | some _ => fun _ => 1

def testValue : Option Probe → Photon → ℂ
  | none => fun _ => 1
  | some f => f.val

def side (f : Option Probe) (q : Photon) := face M b a f q * ‖testValue f q‖

theorem face_nonneg (f : Option Probe) (q : Photon) : 0≤face M b a f q := by
  cases f
  · exact (end_pos ..).le
  · exact zero_le_one

theorem test_meas (f : Option Probe) : Measurable (testValue f) := by
  cases f with
  | none => exact measurable_const
  | some f => exact f.meas

theorem side_meas (f : Option Probe) : Measurable (side M b a f) := by
  have hm : Measurable (face M b a f) := by
    cases f
    · exact matter_meas M b a
    · exact measurable_const
  exact hm.mul (test_meas f).norm

theorem side_nonneg (f : Option Probe) (q : Photon) : 0≤side M b a f q :=
  mul_nonneg (face_nonneg _ _ _ _ _) (norm_nonneg _)

theorem side_square {a : ℝ} (ha : 0<a) (f : Option Probe) :
    Integrable (fun q => cov M b q * side M b a f q ^ 2) photonLaw := by
  cases f with
  | none =>
    simpa only [side,face,testValue,norm_one,mul_one] using line_finite M b ha
  | some f =>
    obtain ⟨B,_,hB⟩ := cov_bounded M b
    simp only [side,face,testValue,one_mul]
    apply (f.finite.const_mul B).mono'
      ((cov_meas M b).mul (f.meas.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_of_nonneg (mul_nonneg (cov_nonneg M b q) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hB q) (sq_nonneg _)

structure Line where
  kind : Kind
  left : Option Probe
  right : Option Probe

namespace Line
variable (l : Line)
def pay (q : Photon) := face M l.kind a l.left q * face M l.kind a l.right q
def value (q : Photon) := (cov M l.kind q:ℂ)*testValue l.left q*testValue l.right q

theorem value_meas : Measurable (l.value M) :=
  ((Complex.continuous_ofReal.measurable.comp (cov_meas M l.kind)).mul
    (test_meas l.left)).mul (test_meas l.right)

theorem finite {a : ℝ} (ha : 0<a) :
    Integrable (fun q => ‖l.value M q‖ * l.pay M a q) photonLaw := by
  let u := side M l.kind a l.left
  let v := side M l.kind a l.right
  have he (q : Photon) : ‖l.value M q‖ * l.pay M a q = cov M l.kind q * (u q*v q) := by
    rw [value,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cov_nonneg _ _ _)]
    unfold u v side pay
    ring
  simp_rw [he]
  refine ((side_square M l.kind ha l.left).add
      (side_square M l.kind ha l.right)).mono'
    ((cov_meas M l.kind).mul ((side_meas _ _ _ _).mul
      (side_meas _ _ _ _))).aestronglyMeasurable ?_
  filter_upwards with q
  change ‖cov M l.kind q * (u q*v q)‖ ≤ cov M l.kind q*u q^2 + cov M l.kind q*v q^2
  rw [Real.norm_of_nonneg (mul_nonneg (cov_nonneg _ _ _)
    (mul_nonneg (side_nonneg _ _ _ _ _) (side_nonneg _ _ _ _ _))),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (cov_nonneg _ _ _)
  nlinarith [sq_nonneg (u q-v q),sq_nonneg (u q),sq_nonneg (v q)]
end Line

end UV.FixedShell

end

/-! All independent photon variables in the same product measure. Spatial balance and finite polarization contractions can be imposed as bounded measurable multipliers without losing a frequency variable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {J : Type} [Fintype J]
abbrev Momenta (J : Type) := J → Photon
abbrev photons (J : Type) [Fintype J] : Measure (Momenta J) :=
  Measure.pi (fun _ : J => photonLaw)

variable (M : Model) (a : ℝ) (L : J → Line)

def wickValue (q : Momenta J) := ∏ j,(L j).value M (q j)
def wickPay (q : Momenta J) := ∏ j,(L j).pay M a (q j)

theorem wick_meas : Measurable (wickValue M L) :=
  Finset.measurable_fun_prod _ fun i _ => ((L i).value_meas M).comp (measurable_pi_apply _)

theorem wick_nonneg (q : Momenta J) : 0≤wickPay M a L q :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (face_nonneg _ _ _ _ _) (face_nonneg _ _ _ _ _)

theorem wick_finite {a : ℝ} (ha : 0<a) :
    Integrable (fun q => ‖wickValue M L q‖ * wickPay M a L q) (photons J) := by
  simp only [wickValue,wickPay,norm_prod,←Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i => (L i).finite M ha)

end UV.FixedShell

end

/-! Absolute integration over the joint carriers, reciprocal indices, auxiliary chord coordinates and independent photon transfers. The matching equation only pairs the list of ends of the graph. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

variable {J X Y : Type} [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] (M : Model) {a : ℝ} (L : J → Line)
    (ρ : Measure X) [IsFiniteMeasure ρ]

abbrev PhaseSpace (J X : Type) := Momenta J × X

def combined (A : PhaseSpace J X → Y → ℂ) (z : PhaseSpace J X × Y) :=
  wickValue M L z.1.1 * A z.1 z.2

theorem joint_graph (ha : 0<a) {A : PhaseSpace J X → Y → ℂ}
    {p : PhaseSpace J X → ℝ} (he : Estimate ν A p)
    (matchEnds : ∀ z, p z = wickPay M a L z.1) :
    ∃ B : ℝ, Absolute (((photons J).prod ρ).prod ν) (combined M L A) B := by
  obtain ⟨C,_,hc⟩ := he.bound
  let g := fun z : PhaseSpace J X => ‖wickValue M L z.1‖*(C*wickPay M a L z.1)
  have hm : Measurable (combined M L A) :=
    ((wick_meas M L).comp (measurable_fst.comp measurable_fst)).mul he.meas
  have hi : Integrable g ((photons J).prod ρ) := by
    have h := ((wick_finite M L ha).const_mul C).mul_prod
      (integrable_const (1:ℝ) (μ:=ρ))
    refine h.congr (ae_of_all _ fun z => ?_)
    change C*(‖wickValue M L z.1‖ * wickPay M a L z.1)*1 =
      ‖wickValue M L z.1‖*(C*wickPay M a L z.1)
    ring
  refine ⟨_,absolute_joint hm hi (fun z => ?_)⟩
  have h := (hc z).scale (wickValue M L z.1)
  rw [matchEnds] at h
  exact h

end UV.FixedShell

end

/-! Wick matching is purely discrete. A tested end consumes no matter mark. An internal end consumes exactly one mark on the indicated mode and frequency up to orientation. This derives the entire joint majorant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {n : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
abbrev Sample (n : ℕ) (X : Type) := PhaseSpace (Fin n) X

inductive Wired (M : Model) (i : Fin n) (b : Kind) :
    Option Probe → List (Leg (Sample n X)) → Prop where
  | probe (f : Probe) : Wired M i b (some f) []
  | mark (d : Leg (Sample n X)) (hk : d.kind=b)
      (hp : ∀ z, ‖kick d z‖ = ‖orderedTorusMomentum M.δ (z.1 i).1‖)
      (ht : ∀ z, |d.freq z| = |(z.1 i).2|) : Wired M i b none [d]

theorem Wired.payment {M : Model} {i : Fin n} {b : Kind} {f l}
    (h : Wired (X:=X) M i b f l) (a : ℝ) (z : Sample n X) :
    cost a l z = face M b a f (z.1 i) := by
  cases h with
  | probe => rfl
  | mark d hk hp ht =>
    rw [cost,List.map_singleton,List.prod_singleton,endPrice,hk,face,matter,endCost,endCost,hp]
    cases b with
    | transverse => rfl
    | coulomb => rw [timeCost,timeCost,scalarWidth,scalarWidth,ht]

def Matched (M : Model) (L : Fin n → Line) (l : List (Leg (Sample n X))) :=
  ∃ u v : Fin n → List (Leg (Sample n X)),
    (∀ i, Wired M i (L i).kind (L i).left (u i)) ∧
    (∀ i, Wired M i (L i).kind (L i).right (v i)) ∧
    l.Perm (List.ofFn (fun i => u i ++ v i)).flatten

theorem Matched.payment {M : Model} {L : Fin n → Line} {l : List (Leg (Sample n X))}
    (h : Matched M L l) (a : ℝ) (z : Sample n X) :
    cost a l z = wickPay M a L z.1 := by
  obtain ⟨u,v,hu,hv,hp⟩ := h
  rw [cost_perm a hp z,cost_join,List.map_ofFn,Fin.prod_ofFn,wickPay]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (cost_append a (u i) (v i) z).trans
    (congrArg₂ (· * ·) ((hu i).payment a z) ((hv i).payment a z))

theorem graph_bound (p : Parameters) (L : Fin n → Line) (ρ : Measure X)
    [IsFiniteMeasure ρ] {μ : Measure Y} [SFinite μ] {A : Sample n X → Y → ℂ} {l}
    (h : Diagram p μ A l) (hw : Matched p.model L l) :
    ∃ B : ℝ, Absolute (((photons (Fin n)).prod ρ).prod μ)
      (combined p.model L A) B :=
  joint_graph p.model L ρ p.ha h.estimate (hw.payment p.a)

end UV.FixedShell

end

/-! A single Wick-contracted coefficient can retain any finite array of independent real and lattice variables. Products below use product measures and preserve the actual integrands. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

structure Term where
  base : Type
  [ms : MeasurableSpace base]
  μ : Measure base
  [sf : SFinite μ]
  val : base → ℂ

attribute [instance] Term.ms Term.sf

namespace Term

def good (u : Term) := Integrable u.val u.μ
def value (u : Term) := ∫ z,u.val z ∂u.μ
def mass (u : Term) := ∫ z,‖u.val z‖ ∂u.μ
def constant (c : ℂ) : Term where
  base := Unit
  μ := Measure.dirac ()
  val _ := c

def scale (c : ℂ) (u : Term) : Term where
  base := u.base
  μ := u.μ
  val z := c*u.val z

def mul (u v : Term) : Term where
  base := u.base × v.base
  μ := u.μ.prod v.μ
  val z := u.val z.1 * v.val z.2

theorem good_mul {u v : Term} (hu : u.good) (hv : v.good) : (u.mul v).good :=
  Integrable.mul_prod hu hv

theorem value_mul (u v : Term) : (u.mul v).value = u.value*v.value :=
  integral_prod_mul u.val v.val

theorem mass_mul (u v : Term) : (u.mul v).mass = u.mass*v.mass := by
  simp only [mul,mass,norm_mul]
  exact integral_prod_mul (fun x => ‖u.val x‖) (fun y => ‖v.val y‖)

theorem value_scale (c : ℂ) (u : Term) : (u.scale c).value = c*u.value :=
  integral_const_mul _ _

theorem good_scale {u : Term} (hu : u.good) (c : ℂ) : (u.scale c).good :=
  Integrable.const_mul hu c

theorem good_const (c : ℂ) : (constant c).good := by
  change Integrable (fun _ : Unit => c) (Measure.dirac ())
  exact integrable_const _

theorem value_const (c : ℂ) : (constant c).value=c := by simp [value,constant]

variable {n : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Parameters) (L : Fin n → Line) (ρ : Measure X) [IsFiniteMeasure ρ]
    (μ : Measure Y) [SFinite μ] (A : Sample n X → Y → ℂ)

def graph : Term where
  base := Sample n X × Y
  μ := ((photons (Fin n)).prod ρ).prod μ
  val := combined p.model L A

theorem graph_good {l} (h : Diagram p μ A l) (hw : Matched p.model L l) :
    (graph p L ρ μ A).good := by
  obtain ⟨_,hi,_⟩ := graph_bound p L ρ h hw
  exact hi
end Term

end UV.FixedShell

end

/-! Finite sums of joint integrands, possibly on different spaces for different contractions. Multiplication is the Cartesian product of lists. All summands have absolute integrals separately. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

abbrev Coeff := List Term
namespace Coeff

def Good (u : Coeff) := ∀ t ∈ u, Term.good t
def sum (u : Coeff) := (u.map Term.value).sum
def weight (u : Coeff) := (u.map Term.mass).sum
def times (u v : Coeff) := u.flatMap (fun a => v.map (Term.mul a))
def scale (c : ℂ) (u : Coeff) := u.map (Term.scale c)

variable {u v : Coeff}

theorem singleton {a : Term} (h : a.good) : Good [a] := by
  simpa [Good] using h

theorem append (h : Good u) (k : Good v) : Good (u++v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (k a)

theorem good_times (h : Good u) (k : Good v) : Good (times u v) := by
  intro c hc
  obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  exact Term.good_mul (h _ ha) (k _ hb)

theorem good_scale (c : ℂ) (h : Good u) : Good (scale c u) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Term.good_scale (h _ hb) _

theorem sum_cons (x : Term) (u : Coeff) : sum (x::u) = x.value+sum u := by
  rw [sum,List.map_cons,List.sum_cons]; rfl

theorem sum_append (u v : Coeff) : sum (u++v) = sum u + sum v := by
  rw [sum,List.map_append,List.sum_append]; rfl

theorem sum_scale (c : ℂ) (u : Coeff) : sum (scale c u) = c*sum u := by
  induction u with
  | nil => simp [sum,scale]
  | cons x u ih =>
    change sum ((x.scale c)::scale c u) = c*sum (x::u)
    rw [sum_cons,sum_cons,Term.value_scale,ih,mul_add]

theorem sum_row (t : Term) (v : Coeff) :
    sum (v.map (Term.mul t)) = t.value*sum v := by
  induction v with
  | nil => simp [sum]
  | cons x v ih =>
    rw [List.map_cons,sum_cons,sum_cons,Term.value_mul,ih,mul_add]

theorem sum_times (u v : Coeff) : sum (times u v) = sum u*sum v := by
  induction u with
  | nil => simp [sum,times]
  | cons x u ih =>
    change sum (v.map (Term.mul x) ++ times u v) = sum (x::u)*sum v
    rw [sum_append,sum_cons,sum_row,ih,add_mul]

theorem abs_sum (u : Coeff) : ‖sum u‖ ≤ weight u := by
  induction u with
  | nil => simp [sum,weight]
  | cons x u ih =>
    rw [sum_cons,weight,List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _) ih)

end Coeff

end UV.FixedShell

end

/-! The same finite recurrence implements exponentiation of a connected source and formal division by a nonzero vacuum series. Every product still has the joint product measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

namespace Coeff

theorem flatten_good {u : List Coeff} (h : ∀ v ∈ u,Good v) : Good u.flatten := by
  intro t ht
  obtain ⟨v,hv,he⟩ := List.mem_flatten.mp ht
  exact h v hv t he

theorem flatten_sum (u : List Coeff) : sum u.flatten = (u.map sum).sum := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    rw [List.flatten_cons,sum_append,ih,List.map_cons,List.sum_cons]

def solve (a : ℕ → Coeff) (b : ℕ → ℕ → Coeff) (n : ℕ) : Coeff :=
  a n ++ (List.ofFn (fun i : Fin n => times (b n i.val) (solve a b i.val))).flatten
termination_by n
decreasing_by exact i.isLt

theorem solve_good {a : ℕ → Coeff} {b : ℕ → ℕ → Coeff} (ha : ∀ n,Good (a n))
    (hb : ∀ n i, i<n → Good (b n i)) (n : ℕ) : Good (solve a b n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [solve]
    refine append (ha n) (flatten_good (fun v hv => ?_))
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact good_times (hb _ _ i.isLt) (ih _ i.isLt)

theorem solve_value (a : ℕ → Coeff) (b : ℕ → ℕ → Coeff) (n : ℕ) :
    sum (solve a b n) = sum (a n)+∑ i : Fin n,sum (b n i.val)*sum (solve a b i.val) := by
  rw [solve,sum_append,flatten_sum,List.map_ofFn,Fin.sum_ofFn]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => sum_times _ _

def quotient (c : ℂ) (A D : ℕ → Coeff) :=
  solve (fun n => scale c⁻¹ (A n)) (fun n i => scale (-c⁻¹) (D (n-i)))

theorem quotient_good (c : ℂ) {A D : ℕ → Coeff} (ha : ∀ n,Good (A n))
    (hd : ∀ n,Good (D n)) (n : ℕ) : Good (quotient c A D n) :=
  solve_good (fun r => good_scale _ (ha r)) (fun _ _ _ => good_scale _ (hd _)) n

theorem quotient_value {c : ℂ} (hc : c≠0) (A D : ℕ → Coeff) (n : ℕ) :
    c*sum (quotient c A D n) + (∑ i : Fin n,sum (D (n-i.val))*sum (quotient c A D i.val)) =
      sum (A n) := by
  conv_lhs =>
    lhs
    rhs
    unfold quotient
    rw [solve_value]
  simp only [sum_scale,neg_mul,mul_assoc,Finset.sum_neg_distrib,←Finset.mul_sum]
  unfold quotient
  rw [←sub_eq_add_neg,←mul_sub,mul_inv_cancel_left₀ hc,sub_add_cancel]

end Coeff

end UV.FixedShell

end

/-! Exponentiate the relative vacuum logarithm, then compare a tested source and its full vacuum normalization. These are equalities of finite-order coefficients. They need no assumption on convergence in electric charge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

namespace Coeff

def exponential (c : ℂ) (L : ℕ → Coeff) :=
  solve (fun n => if n = 0 then [Term.constant c] else [])
    (fun n i => scale ((n:ℂ)⁻¹ * ((n-i:ℕ):ℂ)) (L (n-i)))

theorem exponential_good (c : ℂ) {L : ℕ → Coeff} (hl : ∀ n,Good (L n)) (n : ℕ) :
    Good (exponential c L n) := by
  apply solve_good _ (fun _ _ _ => good_scale _ (hl _))
  intro k
  split
  · exact singleton (Term.good_const c)
  · simp [Good]

theorem exponential_zero (c : ℂ) (L : ℕ → Coeff) :
    sum (exponential c L 0) = c := by
  unfold exponential
  rw [solve_value]
  simp [sum,Term.value_const]

theorem exponential_step (c : ℂ) (L : ℕ → Coeff) (n : ℕ) :
    ((n+1:ℕ):ℂ)*sum (exponential c L (n+1)) =
      ∑ i : Fin (n+1),((n+1-i.val:ℕ):ℂ)*sum (L (n+1-i.val))*sum (exponential c L i.val) := by
  unfold exponential
  rw [solve_value,if_neg (Nat.succ_ne_zero _),show sum [] = 0 from rfl,
    zero_add,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [sum_scale,←mul_assoc,←mul_assoc,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

def derivative (D : ℕ → Coeff) (n : ℕ) := scale ((n+1:ℕ):ℂ) (D (n+1))

theorem normalize_source (p : Parameters)
    {D A : ℕ → Coeff} (hd : ∀ n,Good (D n)) (ha : ∀ n,Good (A n)) (n : ℕ) :
    let c := (zeroChargeVacuum p.model p.T:ℂ)
    c ≠ 0 ∧ Good (quotient c A D n) ∧ Good (quotient c (derivative D) D n) ∧
      c * sum (quotient c A D n) +
        (∑ i : Fin n,sum (D (n-i.val))*sum (quotient c A D i.val)) = sum (A n) := by
  intro c
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (vacuum_product p.model p.ht.le).1).ne'
  exact ⟨hc,quotient_good c ha hd _,quotient_good c
    (fun _ => good_scale _ (hd _)) hd _,quotient_value hc A D n⟩

end Coeff

end UV.FixedShell

end

/-! Vacuum source at finitely many marked times. The strictly retarded Volterra matrix has identity determinant after any instantaneous insertion. Eliminating the interior gives exactly the mixed-boundary Green determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix
abbrev Sq (J : Type) := Matrix J J ℂ

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Retarded (t : I → ℝ) (L : Sq I) := ∀ i j, t i ≤ t j → L i j = 0

def LocalTime (t : I → ℝ) (V : Sq I) := ∀ i j,t i ≠ t j → V i j = 0

omit [DecidableEq I] in
theorem Retarded.mul {t : I → ℝ} {L V : Sq I}
    (hl : Retarded t L) (hv : LocalTime t V) : Retarded t (L*V) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : t k = t j
  · rw [hl i k (by rw [he]; exact h),zero_mul]
  rw [hv k j he,mul_zero]

theorem Retarded.det {t : I → ℝ} {L : Sq I} (hl : Retarded t L) :
    (1+L).det=1 := by
  let b := fun i => -t i
  have h : (1+L).BlockTriangular b := by
    intro i j hij
    have hlt : t i < t j := neg_lt_neg_iff.mp hij
    rw [Matrix.add_apply,Matrix.one_apply_ne (ne_of_apply_ne t hlt.ne),
      hl _ _ hlt.le,add_zero]
  rw [h.det]
  apply Finset.prod_eq_one
  intro a _
  have hb : (1+L).toSquareBlock b a = 1 := by
    ext i j
    have hi : -t i.val = a := i.property
    have hj : -t j.val = a := j.property
    change (1+L) i.val j.val = _
    rw [Matrix.add_apply,hl i.val j.val (by linarith),add_zero]
    simp [Matrix.one_apply,Subtype.ext_iff]
  rw [hb,Matrix.det_one]

def returnMap (L V : Sq I) (U : Matrix I J ℂ) := (1+L*V)⁻¹ * U

def boundaryMatrix (C : Sq J) (L V : Sq I) (U : Matrix I J ℂ) (F : Matrix J I ℂ) :=
  C - F*V*returnMap L V U

omit [Fintype J] [DecidableEq J] in
theorem pulse_equation {t : I → ℝ} {L V : Sq I} (hl : Retarded t L)
    (hv : LocalTime t V) (U : Matrix I J ℂ) :
    returnMap L V U = U-L*V*returnMap L V U := by
  have hi : IsUnit (1+L*V).det := by rw [(hl.mul hv).det]; exact isUnit_one
  have h : (1+L*V)*returnMap L V U = U := by
    rw [returnMap,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul]
  rw [Matrix.add_mul,Matrix.one_mul] at h
  exact eq_sub_of_add_eq h

theorem pulse_determinant {t : I → ℝ} {L V : Sq I} (hl : Retarded t L)
    (hv : LocalTime t V) (U : Matrix I J ℂ) (B : Matrix J I ℂ) (C : Sq J) :
    (boundaryMatrix C L V U (C*B)).det = C.det * (1+(L-U*B)*V).det := by
  let P := 1+L*V
  have hd : P.det=1 := (hl.mul hv).det
  have hi : IsUnit P.det := by rw [hd]; exact isUnit_one
  have he : boundaryMatrix C L V U (C*B) = C * (1-(B*V*P⁻¹)*U) := by
    rw [boundaryMatrix,returnMap,Matrix.mul_sub,Matrix.mul_one]
    simp only [P,Matrix.mul_assoc]
  rw [he,Matrix.det_mul,Matrix.det_one_sub_mul_comm]
  have hf : (1-U*(B*V*P⁻¹))*P = 1+(L-U*B)*V := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hi,Matrix.mul_one,Matrix.sub_mul,←Matrix.mul_assoc,
      ←add_sub_assoc]
  rw [←hf,Matrix.det_mul,hd,mul_one]

end UV.FixedShell

end

/-! Identify the pulse-source matrices for arbitrary finite sets of reciprocal modes, times and spin slots. The bulk propagator is exactly the slab Green function with the pre-insertion value on the jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix

variable {I J : Type} [DecidableEq J]

structure Grid (I J : Type) where
  mode : J → Fibre
  site : I → J
  slot : I → Slot
  time : I → ℝ

namespace Grid
variable (r : Grid I J) (T : ℝ)

def past : Sq I := Matrix.of fun i j =>
  if r.site i = r.site j ∧ r.time j < r.time i then
    evol (r.mode (r.site i)) (r.time i-r.time j) (r.slot i) (r.slot j) else 0

def kernel : Sq I := Matrix.of fun i j =>
  if r.site i = r.site j then
    before (r.mode (r.site i)) T (r.time i) (r.time j) (r.slot i) (r.slot j) else 0

def start : Matrix I (J × Slot) ℂ := Matrix.of fun i j =>
  if r.site i = j.1 then (evol (r.mode (r.site i)) (r.time i) * hole) (r.slot i) j.2 else 0

def back : Matrix (J × Slot) I ℂ := Matrix.of fun i j =>
  if r.site j = i.1 then ((closing (r.mode i.1) T:ℂ)⁻¹ •
    (hole * evol (r.mode i.1) (T-r.time j))) i.2 (r.slot j) else 0

def finish : Matrix (J × Slot) I ℂ := Matrix.of fun i j =>
  if r.site j = i.1 then (hole * evol (r.mode i.1) (T-r.time j)) i.2 (r.slot j) else 0

def base : Sq (J × Slot) := Matrix.of fun i j =>
  if i.1 = j.1 then compressed (r.mode i.1) T i.2 j.2 else 0

theorem past_retarded : Retarded r.time r.past := by
  intro i j h
  rw [past,Matrix.of_apply,if_neg (fun e => not_lt.mpr h e.2)]

variable [Fintype J]

theorem return_entry (i j : I) :
    (r.start*r.back T) i j =
      if r.site i = r.site j then -adv (r.mode (r.site i)) T
        (r.time i) (r.time j) (r.slot i) (r.slot j) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (r.site i)]
  · by_cases he : r.site i = r.site j
    · rw [if_pos he,adv,Matrix.neg_apply,neg_neg]
      have hm (p : Fibre) : evol p (r.time i) * hole *
          ((closing p T:ℂ)⁻¹ • (hole * evol p (T-r.time j))) =
          (closing p T:ℂ)⁻¹ • (evol p (r.time i) * hole * evol p (T-r.time j)) := by
        rw [mul_smul_comm,←mul_assoc,mul_assoc _ hole hole,hole_sq]
      rw [←hm,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by simp only [start,back,of_apply,if_true,if_pos he.symm]
    simp [start,back,he,Ne.symm he]
  · intro k _ hk
    simp [start,Ne.symm hk]
  · simp

theorem kernel_eq (ht : 0≤T) : r.past - r.start*r.back T = r.kernel T := by
  ext i j
  rw [Matrix.sub_apply,return_entry,past,kernel,of_apply,of_apply]
  by_cases he : r.site i=r.site j
  · rw [if_pos he,if_pos he,sub_neg_eq_add]
    by_cases hu : r.time j < r.time i
    · rw [if_pos ⟨he,hu⟩,before,if_pos hu,←jumps _ T ht,Matrix.sub_apply,sub_add_cancel]
    rw [if_neg (fun h => hu h.2),zero_add,before,if_neg hu]
  rw [if_neg (fun h => he h.1),if_neg he,if_neg he,sub_zero]

end Grid

end UV.FixedShell

end

/-! Exact Taylor germ of the normalized finite marked source. The small argument in the analytic proof is a variation about zero electric field. It places no restriction on the background hopping multiplier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def loopSum (G V : Sq I) :=
  -(∑' n : ℕ, ((-(G*V))^(n+1)).trace / (n+1))

theorem det_variation (G V : Sq I) (h : ‖G*V‖<1) :
    (1+G*V).det = Complex.exp (loopSum G V) := by
  have hu := twoBand_contractive_det_series (-(G*V)) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at hu

theorem relative_source (D S : Sq I) {V C : ℝ → Sq I}
    (hv : ContinuousAt V 0) (hc : ContinuousAt C 0) (hv0 : V 0 = 0) (hc0 : C 0 = 0) :
    ∀ᶠ e in 𝓝 (0:ℝ),
      (1+D*V e).det/(1+S*C e).det = Complex.exp (loopSum D (V e)-loopSum S (C e)) := by
  have hD' : ContinuousAt (fun e => ‖D*V e‖) 0 := (continuousAt_const.mul hv).norm
  have hS' : ContinuousAt (fun e => ‖S*C e‖) 0 := (continuousAt_const.mul hc).norm
  have hD := hD'.eventually
    (gt_mem_nhds (show ‖D*V 0‖ < 1 by rw [hv0,mul_zero,norm_zero]; exact zero_lt_one))
  have hS := hS'.eventually
    (gt_mem_nhds (show ‖S*C 0‖ < 1 by rw [hc0,mul_zero,norm_zero]; exact zero_lt_one))
  filter_upwards [hD,hS] with e he hf
  rw [det_variation _ _ he,det_variation _ _ hf,Complex.exp_sub]

theorem open_variation (D V : Sq I) (hv : ‖D*V‖<1) :
    HasSum (fun n : ℕ => (-(D*V))^n * D) (Ring.inverse (1+D*V) * D) := by
  have h : ‖-(D*V)‖<1 := by rwa [norm_neg]
  have hg : HasSum (fun n : ℕ => (-(D*V))^n) (Ring.inverse (1-(-(D*V)))) := by
    rw [NormedRing.inverse_one_sub _ h]
    exact (summable_geometric_of_norm_lt_one h).hasSum
  rw [sub_neg_eq_add] at hg
  exact hg.mul_right D

end UV.FixedShell

end

/-! The hole boundary signal is the genuine evolved signal. Its determinant is the background determinant times the full finite-source determinant, for every real background hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix

theorem compress_back (p : Fibre) {T : ℝ} (hT : 0≤T) (s : ℝ) :
    compressed p T * ((closing p T:ℂ)⁻¹ • (hole * evol p (T-s))) =
      hole * evol p (T-s) := by
  have hh : hole * evol p T * hole = (closing p T:ℂ) • hole :=
    (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).1
  have hn : (closing p T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (closing_pos p hT).1).ne'
  rw [compressed,hh,mul_smul_comm,←mul_assoc,add_mul,particle_hole,zero_add,
    smul_mul_assoc,hole_sq,smul_mul_assoc,inv_smul_smul₀ hn]

namespace Grid
variable {I J : Type} [DecidableEq J] [Fintype J] (r : Grid I J) {T : ℝ}

theorem finish_eq (ht : 0≤T) : r.base T * r.back T = r.finish T := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · by_cases he : r.site j = i.1
    · rw [finish,Matrix.of_apply,if_pos he,←compress_back _ ht,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [base,back,he]
    simp [base,back,finish,he]
  · intro k _ hk
    simp [base,Ne.symm hk]
  · simp

variable [Fintype I] [DecidableEq I]

theorem transfer_det (ht : 0≤T) {V : Sq I} (hv : LocalTime r.time V) :
    (boundaryMatrix (r.base T) r.past V r.start (r.finish T)).det =
      (r.base T).det * (1+r.kernel T*V).det := by
  rw [←r.finish_eq ht,pulse_determinant r.past_retarded hv,r.kernel_eq T ht]

end Grid

end UV.FixedShell

end

/-! Removal of diagonal vacuum cycles at the source. Every surviving closed word carries either an explicit marked hopping or a full-minus-empty Green difference. The single-slot odd term vanishes before the trace is integrated. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix

variable {A : Type} [Ring A]

def bridgeSum (u v w : A) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), v^i * w * u^(n-i)

theorem bridge_step (u v w : A) (n : ℕ) :
    bridgeSum u v w (n+1) = bridgeSum u v w n * u + v^(n+1)*w := by
  rw [bridgeSum,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,
    bridgeSum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [show n+1-i=n-i+1 by have h := Finset.mem_range.mp hi; omega,
    pow_succ,←mul_assoc]

theorem bridge_power (u v : A) (n : ℕ) :
    u^(n+1) - v^(n+1) = bridgeSum u v (u-v) n := by
  induction n with
  | zero => simp [bridgeSum]
  | succ n ih =>
    rw [bridge_step,←ih,pow_succ u (n+1),pow_succ v (n+1),sub_mul,mul_sub]
    abel

theorem bridge_add (u v w z : A) (n : ℕ) :
    bridgeSum u v (w+z) n = bridgeSum u v w n + bridgeSum u v z n := by
  simp only [bridgeSum,mul_add,add_mul,Finset.sum_add_distrib]

theorem remove_diagonal (D S C P : A) (n : ℕ) :
    (D*(C+P))^(n+1) - (S*C)^(n+1) =
      bridgeSum (D*(C+P)) (S*C) ((D-S)*(C+P)) n +
      bridgeSum (D*(C+P)) (S*C) (S*P) n := by
  rw [bridge_power,←bridge_add,show D*(C+P)-S*C = (D-S)*(C+P)+S*P by
    rw [sub_mul,mul_add S]; abel]

theorem linear_removal (p : Fibre) {T : ℝ} (ht : 0≤T) (t : ℝ) (C : Spin)
    (u : ℂ) (x : K) :
    (before p T t t * (C+u • alpha x)).trace -
        (before (empty p) T t t * C).trace =
      ((before p T t t - before (empty p) T t t) * (C+u • alpha x)).trace := by
  rw [←trace_sub,show before p T t t * (C+u • alpha x) - before (empty p) T t t * C =
      (before p T t t - before (empty p) T t t) * (C+u • alpha x) +
      before (empty p) T t t * (u • alpha x) by rw [sub_mul,mul_add (before (empty p) T t t)]; abel,
    trace_add,mul_smul_comm,trace_smul,before_off p ht,smul_zero,add_zero]

end UV.FixedShell

end

/-! Resolve the distinguished full-minus-empty kernel before a contact, including a time on the diagonal. The right side is an ordinary mixed-slot product with one additional elementary charged segment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {T t s : ℝ}

def through (i j : Slot) (V : Spin) : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => (A*V) i j
       map_add' := fun A B => by rw [add_mul]; rfl
       map_smul' := fun z A => by rw [smul_mul_assoc]; rfl } : Spin →ₗ[ℂ] ℂ)

theorem cut_int (p : Fibre) (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    Integrable (fun u => green (empty p) T t u * mixing p * green p T u s)
      (spanTime T) := by
  have hi := (resolvent_identity (empty p) p ht hs).1
  have hh : generator (empty p) - generator p = -mixing p := by
    rw [unperturbed,generator_split]; abel
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ht.1.trans ht.2)] at hi
  have he : (fun u => green (empty p) T t u * mixing p * green p T u s) =
      -insertion (empty p) p T t s := by
    funext u
    rw [Pi.neg_apply,insertion,hh,mul_neg,neg_mul,neg_neg]
  rw [he]
  exact hi.neg

theorem difference_entry (p : Fibre) (ht : t∈Icc 0 T) (hs : s∈Icc 0 T)
    (V : Spin) (i j : Slot) :
    ((before p T t s - before (empty p) T t s)*V) i j =
      -(∫ u, ∑ k : Slot, (green (empty p) T t u * mixing p) i k *
        (green p T u s * V) k j ∂spanTime T) := by
  have h := congrArg (through i j V) (before_difference p ht hs)
  rw [map_neg,intervalIntegral.integral_of_le (ht.1.trans ht.2),
    ←(through i j V).integral_comp_comm (cut_int p ht hs)] at h
  refine h.trans ?_
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards with u
  change (green (empty p) T t u * mixing p * green p T u s * V) i j = _
  rw [mul_assoc _ (green p T u s) V,Matrix.mul_apply]

end UV.FixedShell

end

/-! Split the difference at the distinguished position of a cyclic word. The auxiliary hop has no photon end. Each term after this exact split is an instance of the same diagram theorem. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] (p : Parameters)

def splice (d : Reading X) (k : Slot) (tail : ℕ → Reading X) : ℕ → Reading X
  | 0 => ⟨.unmarked d.translation,false,false,d.translation,d.left,k⟩
  | 1 => {d with active := true, pre := false, left := k}
  | n+2 => tail n

def supplied (d : Reading X) (x : X) (j : Site) := atSite p.model (j+d.translation.move x)
def slotEdge (d : Reading X) (x : X) (j : Site) := chargedEdge p.model (d.segment p) x j

theorem splice_entry (d : Reading X) (tail : ℕ → Reading X)
    (x : X) (j : Site) {t s : ℝ} (ht : t∈Icc 0 p.T) (hs : s∈Icc 0 p.T) :
    let r := supplied p d x j
    ((before r p.T t s - before (empty r) p.T t s) * d.event.value p.model p.a x j s)
        d.left d.right =
      -(∫ u, ∑ k : Slot, (slotEdge p (splice d k tail 0) x j).val t u *
        (slotEdge p (splice d k tail 1) x j).val u s ∂spanTime p.T) := by
  intro r
  refine (difference_entry r ht hs _ _ _).trans ?_
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=p.T))] with u hu
  have h := Ioc_subset_Icc_self hu
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold slotEdge
  rw [Reading.entry _ _ _ _ h ht,Reading.entry _ _ _ _ hs h]
  rfl

theorem split_loop (n : ℕ) (d : Reading X) (k : Slot) (tail : ℕ → Reading X) :
    Diagram p (traceLaw n) (loopValue p n (splice d k tail))
      (loopEnds n (splice d k tail)) :=
  .loop n (splice d k tail) (r:=0) (by omega) (by exact True.intro)

def marked {m : ℕ} (b : Route X) (l : Chord X m) (d : Reading X)
    (tail : ℕ → Reading X) : ℕ → Reading X
  | 0 => {d with event := .pair b l, active := false, pre := true}
  | n+1 => tail n

theorem marked_loop {m : ℕ} (n : ℕ) (b : Route X) (l : Chord X m)
    (d : Reading X) (tail : ℕ → Reading X) :
    Diagram p (traceLaw n) (loopValue p n (marked b l d tail))
      (loopEnds n (marked b l d tail)) :=
  .loop n (marked b l d tail) (r:=0) (by omega) (by exact True.intro)

theorem cycle_pivot {I : Type} [Fintype I] (b w a : Sq I) :
    (b*w*a).trace=(w*(a*b)).trace := by
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]

end UV.FixedShell

end

/-! The undifferentiated kinetic and hopping symbols, the translated straight-link jet and the exact temporal difference on the composite channel. The two terms share their intermediate momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {f : K → E}

theorem zeroth (f : K → E) (u : Directions 0) (k : K) : mark f u k = f k := by
  rw [mark,iteratedFDeriv_zero_apply]

theorem chord_derivative (hf : ContDiff ℝ ∞ f) (u : Directions n)
    (v : UnitVector Spatial) (k p : K) (s : ℝ) :
    HasDerivAt (fun r : ℝ => mark f u (k+s • p+r • v.val))
      (mark f (Fin.cons v u) (k+s • p)) 0 := by
  simpa only [one_smul,zero_smul,add_zero] using mark_step hf u v (k+s • p) 1 0

theorem folded_difference (M : Model) (u : Directions n) (w : Directions m)
    (v : UnitVector Spatial) (k b p : K) (hp : p=‖p‖ • v.val) :
    let f := repairKineticRoot M.m M.τ
    mark f u (k+p)*mark f w (b+p) - mark f u k * mark f w b =
      (∫ t in (0:ℝ)..1,‖p‖ • mark f (Fin.cons v u) (k+t • p)) * mark f w (b+p) +
      mark f u k * (∫ t in (0:ℝ)..1,‖p‖ • mark f (Fin.cons v w) (b+t • p)) := by
  intro f
  have hf : ContDiff ℝ ∞ f := repair_kinetic_root_contDiff M.hm M.ht
  rw [←endpoint_difference hf u v k p hp,←endpoint_difference hf w v b p hp]
  ring

variable {X : Type} [MeasurableSpace X]

def restRoute (X : Type) [MeasurableSpace X] : Route X :=
  ⟨fun _ => 0,measurable_const⟩

theorem no_mark (M : Model) (a : ℝ) (l : Chord X 0) (x : X) (j : Site) (t : ℝ) :
    let b := restRoute X
    let p := atSite M j
    offVertex M a b l x j t = mixing p ∧
    (M.m:ℂ) • beta + onVertex M a b l l x j t = (kinetic p:ℂ) • beta := by
  intro b p
  have hs : shift l x = 0 := by simp [shift]
  have hf : transfer l x = 0 := by simp [transfer]
  have hh : phases a l x t = 1 := by simp [phases]
  constructor
  · rw [offVertex,hh,one_smul,paired,hopMark,zeroth,hs]
    simp only [b,restRoute,add_zero]
    rfl
  rw [onVertex,hh,mul_one,one_smul]
  simp only [squareSpin,rootAt,lmark,zeroth,b,restRoute,stepRoute,hf,hs,add_zero]
  rw [←add_smul,←Complex.ofReal_add,←sq,repair_kinetic_square M.hm M.ht.le]
  rfl

theorem exact_split (M : Model) (a : ℝ) (l : Chord X 0) (x : X) (j : Site) (t : ℝ) :
    (M.m:ℂ) • beta + onVertex M a (restRoute X) l l x j t +
      offVertex M a (restRoute X) l x j t = generator (atSite M j) := by
  rw [(no_mark M a l x j t).2,(no_mark M a l x j t).1,←generator_split]

end UV.FixedShell

end

/-! Fourier tests come from genuine fields. Any L² charged endpoint and any continuous slab path of spatial L² photon tests are allowed. These include smooth tests on the compact slab and rectangular spatial torus after taking unit-period coordinates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev Space := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3)))
def basis (j : Site) : Space := UnitAddTorus.mFourierBasis j

theorem basis_orthogonal : Orthonormal ℂ basis := UnitAddTorus.mFourierBasis.orthonormal

def sampled (f : Space) : Test where
  val j := inner ℂ (basis j) f
  square := basis_orthogonal.inner_products_summable f

theorem sampled_value (f : Space) (j : Site) :
    (sampled f).val j = UnitAddTorus.mFourierCoeff f j := by
  rw [←UnitAddTorus.mFourierBasis_repr,HilbertBasis.repr_apply_apply]
  rfl

theorem sampled_cost (f : Space) : (sampled f).cost ≤ ‖f‖^2 :=
  basis_orthogonal.tsum_inner_products_le f

variable {f : ℝ → Space} {T : ℝ}
def history (f : ℝ → Space) (j : Site) (t : ℝ) := inner ℂ (basis j) (f t)

theorem history_cont (hf : Continuous f) (j : Site) :
    Continuous (history f j) := continuous_const.inner hf

theorem history_sum (hf : Continuous f) (T : ℝ) :
    Summable (fun j => ∫ t,‖history f j t‖^2 ∂spanTime T) := by
  have hi (j : Site) : Integrable (fun t => ‖history f j t‖^2) (spanTime T) :=
    ((history_cont hf j).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hk : Integrable (fun t => ‖f t‖^2) (spanTime T) :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb (s : Finset Site) : (∑ j ∈ s,∫ t,‖history f j t‖^2 ∂spanTime T) ≤
      ∫ t,‖f t‖^2 ∂spanTime T := by
    rw [←integral_finset_sum s (fun j _ => hi j)]
    exact integral_mono (integrable_finset_sum _ fun j _ => hi j) hk
      (fun t => basis_orthogonal.sum_inner_products_le (f t))
  exact summable_of_sum_le (fun _ => integral_nonneg fun _ => sq_nonneg _) hb

theorem bounded_history (hf : Continuous f) (T : ℝ) (j : Site) :
    ∃ C : ℝ, 0≤C ∧ ∀ t ∈ Icc 0 T, ‖history f j t‖ ≤ C := by
  obtain ⟨B,h⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_bound_of_continuousOn
    (history_cont hf j).continuousOn
  exact ⟨max 0 B,le_max_left _ _,fun t ht => (h t ht).trans (le_max_right _ _)⟩

end UV.FixedShell

end

/-! Angular Plancherel with the physical 2π normalization constructs the entire joint Fourier photon test. No hypothesis of absolute Fourier summability is required. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {f : ℝ → Space} {T : ℝ}

def clippedTest (f : ℝ → Space) (T : ℝ) (j : Site) :=
  (Icc 0 T).indicator (history f j)

def probeMap (f : ℝ → Space) (T : ℝ) (q : Photon) :=
  angular T (clippedTest f T q.1) q.2

theorem clipped_meas (hf : Continuous f) (T : ℝ) (j : Site) :
    Measurable (clippedTest f T j) :=
  (history_cont hf j).measurable.indicator measurableSet_Icc

theorem probe_meas (hf : Continuous f) (T : ℝ) : Measurable (probeMap f T) := by
  apply measurable_from_prod_countable_right
  intro j
  have h : Measurable (fun z : ℝ × ℝ =>
      clippedTest f T j z.2 * openingFourierWave z.1 z.2) :=
    ((clipped_meas hf T j).comp measurable_snd).mul wave_meas
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem photon_parseval (ht : 0≤T) (hf : Continuous f) (j : Site) :
    Integrable (fun u => ‖probeMap f T (j,u)‖^2) ∧
    (∫ u,‖probeMap f T (j,u)‖^2) = 2*π*(∫ t,‖history f j t‖^2 ∂spanTime T) := by
  obtain ⟨C,hC,h⟩ := bounded_history hf T j
  have hb (t : ℝ) : ‖clippedTest f T j t‖ ≤ C := by
    by_cases hx : t∈Icc 0 T
    · rw [clippedTest,Set.indicator_of_mem hx]; exact h _ hx
    rw [clippedTest,Set.indicator_of_notMem hx,norm_zero]; exact hC
  obtain ⟨hi,he⟩ := angular_square ht _ (clipped_meas hf T j) C hb
  refine ⟨hi,he.trans ?_⟩
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with t ht
  rw [clippedTest,Set.indicator_of_mem (Ioc_subset_Icc_self ht)]

theorem probe_finite (ht : 0≤T) (hf : Continuous f) :
    Integrable (fun q => ‖probeMap f T q‖^2) photonLaw := by
  refine (integrable_prod_iff ((probe_meas hf T).norm.pow_const 2).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun j => (photon_parseval ht hf j).1,?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _),(photon_parseval ht hf _).2]
  exact integrable_count_iff.mpr ((history_sum hf T).mul_left (2*π)).norm

def photonTest (ht : 0≤T) (hf : Continuous f) : Probe :=
  ⟨probeMap f T,probe_meas hf T,probe_finite ht hf⟩

end UV.FixedShell

end

/-! Extract fixed electric orders without a small-hopping condition. The noncommutative fields can be arbitrary finite collections of contacts with strictly positive marked order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Ring A] [Algebra ℂ A] {J : Type} [Fintype J]

def jet (V : J → A) (order : J → ℕ) (z : ℂ) (j : J) := z^(order j) • V j
def chainWord (V : J → A) {n : ℕ} (w : Fin n → J) := (List.ofFn (fun i => V (w i))).prod
def electricDegree (order : J → ℕ) {n : ℕ} (w : Fin n → J) := ∑ i,order (w i)

omit [Fintype J] in
theorem degree_ge (order : J → ℕ) (ho : ∀ j,0<order j) {n : ℕ} (w : Fin n → J) :
    n ≤ electricDegree order w := by
  simpa only [electricDegree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin n => 1)
      (g:=fun i => order (w i)) (fun i _ => ho (w i)))

omit [Fintype J] [Algebra ℂ A] in
theorem word_cons (V : J → A) {n : ℕ} (j : J) (w : Fin n → J) :
    chainWord V (Fin.cons j w) = V j * chainWord V w := by
  simp [chainWord,List.ofFn_succ]

omit [Fintype J] in
theorem degree_cons (order : J → ℕ) {n : ℕ} (j : J) (w : Fin n → J) :
    electricDegree order (Fin.cons j w) = order j + electricDegree order w := by
  simp [electricDegree,Fin.sum_univ_succ]

theorem expansion (V : J → A) (order : J → ℕ) (z : ℂ) (n : ℕ) :
    (∑ j,jet V order z j)^n =
      ∑ w : Fin n → J, z^(electricDegree order w) • chainWord V w := by
  induction n with
  | zero => simp [electricDegree,chainWord]
  | succ n ih =>
    rw [pow_succ',ih,Finset.sum_mul,
      ←(Fin.consEquiv (fun _ : Fin (n+1) => J)).sum_comp
        (fun w => z^(electricDegree order w) • chainWord V w),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    change jet V order z j * (z^(electricDegree order w) • chainWord V w) =
      z^(electricDegree order (Fin.cons j w)) • chainWord V (Fin.cons j w)
    rw [jet,degree_cons,word_cons,pow_add,mul_smul,smul_mul_assoc,mul_smul_comm]

end UV.FixedShell

end

/-! Concrete oriented marks use the actual reciprocal mode and its independent angular frequency. Every mark may take its own unit-interval coordinate, including repeated marks at the same photon transfer. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {n m : ℕ} (M : Model) (i : Fin n) (b : Kind) (r : Bool)

def signed (r : Bool) (k : K) := if r then -k else k
def signedFreq (r : Bool) (ν : ℝ) := if r then -ν else ν

structure Polarization (M : Model) (b : Kind) (r : Bool) where
  val : Site → UnitVector Spatial
  aligned : ∀ j,b=.coulomb →
      signed r (orderedTorusMomentum M.δ j) =
        ‖signed r (orderedTorusMomentum M.δ j)‖ • (val j).val
  transverse : ∀ j,b=.transverse →
      ⟪signed r (orderedTorusMomentum M.δ j),(val j).val⟫ = 0

def radial (p : K) (u : UnitVector Spatial) : UnitVector Spatial :=
  if h : p=0 then u else ⟨‖p‖⁻¹ • p,by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem radial_identity (p : K) (u : UnitVector Spatial) :
    p=‖p‖ • (radial p u).val := by
  unfold radial
  split_ifs with h
  · simp [h]
  · exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) p).symm

def radial_axis (u : UnitVector Spatial) : Polarization M .coulomb r where
  val j := radial (signed r (orderedTorusMomentum M.δ j)) u
  aligned _ _ := radial_identity _ u
  transverse _ he := by cases he

abbrev Cube (m : ℕ) := Fin m → ℝ

variable {M b r}

def directed (u : Polarization M b r) (s : Fin m) : Leg (Sample n (Cube m)) where
  kind := b
  mode z := (z.1 i).1
  measurable := (measurable_pi_apply i |>.comp measurable_fst).fst
  momentum j := signed r (orderedTorusMomentum M.δ j)
  direction := u.val
  aligned := u.aligned
  transverse := u.transverse
  freq z := signedFreq r (z.1 i).2
  freq_meas := by
    cases r <;> simp [signedFreq] <;> fun_prop
  fraction z := max 0 (min 1 (z.2 s))
  fraction_meas := by fun_prop
  inside _ := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem directed_wired (u : Polarization M b r) (s : Fin m) :
    Wired M i b none [directed i u s] := by
  refine Wired.mark _ rfl (fun z => ?_) (fun z => ?_)
  · change ‖signed r (orderedTorusMomentum M.δ (z.1 i).1)‖ = _
    cases r <;> simp [signed]
  change |signedFreq r (z.1 i).2| = _
  cases r <;> simp [signedFreq]

theorem unit_coordinate (u : Polarization M b r) (s : Fin m) (q : Momenta (Fin n)) :
    ∀ᵐ x ∂twoBandPathFractions m,(directed i u s).fraction (q,x)=x s := by
  have h : ∀ᵐ x ∂twoBandPathFractions m,x s ∈ Icc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin m => (volume : Measure ℝ).restrict (Icc 0 1)) s).ae
        (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with x hx
  exact (congrArg (max (0:ℝ)) (min_eq_right hx.2)).trans (max_eq_right hx.1)

end UV.FixedShell

end

/-! Fixed-width bare coefficients. The data of a contraction record incidence, vertices, tests and finite auxiliary coordinates. The proof supplies finiteness for every input term, the connected vacuum coefficients and the divided tested coefficients. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

structure Contraction (p : Parameters) where
  n : ℕ
  lines : Fin n → Line
  aux : Type
  [ma : MeasurableSpace aux]
  fractions : Measure aux
  [fa : IsFiniteMeasure fractions]
  carrier : Type
  [mc : MeasurableSpace carrier]
  law : Measure carrier
  [fc : SFinite law]
  amplitude : Sample n aux → carrier → ℂ
  ends : List (Leg (Sample n aux))
  form : Diagram p law amplitude ends
  pairing : Matched p.model lines ends

attribute [instance] Contraction.ma Contraction.mc Contraction.fa Contraction.fc

namespace Contraction
variable {p : Parameters}

def term (u : Contraction p) :=
  Term.graph p u.lines u.fractions u.law u.amplitude

theorem absolute (u : Contraction p) : u.term.good :=
  Term.graph_good p u.lines u.fractions u.law u.amplitude u.form u.pairing

def order (u : ℕ → List (Contraction p)) (n : ℕ) : Coeff := (u n).map term

theorem order_good (u : ℕ → List (Contraction p)) (n : ℕ) : Coeff.Good (order u n) := by
  intro t ht
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
  exact v.absolute

end Contraction

open Contraction

theorem fixed_width (p : Parameters) (vac tested : ℕ → List (Contraction p)) (n : ℕ) :
    let c := (zeroChargeVacuum p.model p.T:ℂ)
    let D := order vac
    let A := order tested
    let Q := Coeff.quotient c A D
    let W := Coeff.quotient c (Coeff.derivative D) D
    c ≠ 0 ∧ Coeff.Good (D n) ∧ Coeff.Good (A n) ∧ Coeff.Good (Q n) ∧
      Coeff.Good (W n) ∧ ‖Coeff.sum (Q n)‖ ≤ Coeff.weight (Q n) ∧
      c*Coeff.sum (Q n) + (∑ i : Fin n,Coeff.sum (D (n-i.val))*Coeff.sum (Q i.val)) =
        Coeff.sum (A n) := by
  intro c D A Q W
  obtain ⟨hc,hq,hw,he⟩ := Coeff.normalize_source p (order_good vac) (order_good tested) n
  exact ⟨hc,order_good vac _,order_good tested _,hq,hw,Coeff.abs_sum _,he⟩

theorem unit_hopping (M : Model) (hg : M.g=1) (k : Site) :
    let u := atSite M k
    generator u * generator u =
      (((energy M.m (orderedTorusMomentum M.δ k))^2:ℝ):ℂ) • (1:Spin) := by
  intro u
  unfold generator u atSite
  simp only [hg]
  exact repair_hamiltonian_shell M.ht.le _

end UV.FixedShell

end


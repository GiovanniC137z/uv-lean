import UV.ContinueRepairResultKinetic
import UV.GaussianSymbol
import UV.ContinueOrderedTorusShell
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import UV.ContinueTwoBandSpectralPulse
import UV.ContinueOrderedTorusTree
import UV.ContinueOrderedTorusMarks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
  Finset.measurable_fun_sum _ fun i _ => kick_meas _

theorem size_one (l : Chord X n) (x : X) : 1 ≤ size l x :=
  Finset.one_le_prod' fun i _ => le_add_of_nonneg_right (norm_nonneg _)

theorem bill_pos (a : ℝ) (l : Chord X n) (x : X) : 0 < bill a l x :=
  Finset.prod_pos fun i _ => end_pos ..

theorem phase_meas (a : ℝ) (l : Chord X n) :
    Measurable (fun z : X × ℝ => phases a l z.1 z.2) := by
  refine Finset.measurable_fun_prod _ (fun i _ => ?_)
  have hp := (kick_meas (l i)).comp (measurable_fst (β := ℝ))
  have hf := (l i).freq_meas.comp (measurable_fst (β := ℝ))
  unfold markFactor
  refine Measurable.mul (by fun_prop) ?_
  cases (l i).kind with
  | transverse =>
    unfold openingFourierWave
    fun_prop
  | coulomb =>
    exact (Complex.continuous_ofReal.measurable.comp hp.norm).mul
      (pulse_joint.comp (hf.prodMk measurable_snd))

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
    simp only [Fin.cons_zero,Fin.tail,Fin.cons_succ]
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


import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import UV.SwitchedFinishResult
import Mathlib.MeasureTheory.Integral.Prod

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


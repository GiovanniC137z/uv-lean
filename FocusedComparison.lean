import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import UV.SwitchedFinishResult
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import UV.SwitchedFinishIncrement
import UV.NeutralTipContinuousPath
import UV.ExchangeDirectMass
import UV.SwitchedFinishIntegrable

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
    push_cast <;> rfl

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


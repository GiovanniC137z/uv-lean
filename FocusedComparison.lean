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
    simp only [Pi.sub_apply,tested,cap]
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
    rw [fd,show (k:ℝ)*a+a=((k+1:ℕ):ℝ)*a by push_cast;ring,ih,ih]
    push_cast
    simp only [fd,add_mul,one_mul]
    ring

theorem peano_fd {n : ℕ} (h : Peano n F) (k : ℕ) :
    ∃ y : ℝ, Tendsto (fun a => fd a F n (k*a)) (𝓝[>] 0) (𝓝 y) := by
  induction n generalizing F k with
  | zero =>
    refine ⟨F 0,?_⟩
    cases k with
    | zero => simp [fd,tendsto_const_nhds]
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
    have u := e x hx.le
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


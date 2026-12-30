import UV.ChargedDiagonalUniform
import UV.CompletionRadialChargedHeatComparison

/-! A discrete barrier avoids any Brownian path-space assumptions.
At a negative minimum the independent unit barrier forces x < 2r. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.RadialHeatOrder

variable {u d f V : ℝ → ℝ} {t : ℝ}

structure Step (u d f V : ℝ → ℝ) (t : ℝ) : Prop where
  cont : Continuous u
  zero : u 0 = 0
  one : u 1 = 0
  ode : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (d x) x ∧
    HasDerivAt d ((V x+t⁻¹)*u x-t⁻¹*f x) x

theorem Step.unit (s : Step u d f V t) (ht : 0<t) (hV : ∀ x, 0≤V x)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ 1) :
    ∀ x ∈ Icc (0:ℝ) 1, u x ≤ 1 := by
  have h := UV.ExpandedRadialOperator.scalar_barrier_principle (h:=1) (fun x => 1-u x) (fun x => -d x)
    (continuousOn_const.sub s.cont.continuousOn) (by simp [s.zero]) (by simp [s.one])
    (fun x hx => (s.ode x hx).1.const_sub 1) (fun x hx hn => by
      have h1 := sub_neg.mp hn
      have hf' := hf x (Ioo_subset_Icc_self hx)
      refine ⟨_,neg_neg_of_pos ?_, (s.ode x hx).2.neg⟩
      have hp := mul_pos (inv_pos.mpr ht) (sub_pos.mpr (hf'.trans_lt h1))
      have hq := mul_nonneg (hV x) (zero_le_one.trans h1.le)
      nlinarith only [hp,hq])
  exact fun x hx => sub_nonneg.mp (h x hx)

def wall (k r x : ℝ) : ℝ := exp (k*(x-2*r))

theorem wall_gradient (k r x : ℝ) :
    HasDerivAt (wall k r) (k*wall k r x) x := by
  simpa only [wall,mul_one,mul_comm _ k] using
    (((hasDerivAt_id' x).sub_const (2*r)).const_mul k).exp

theorem step_estimate {k a P q b z : ℝ} (hk : k^2 ≤ P) (ha : 0≤a)
    (hb : 0≤b) (ht : 0<t) (hz : a+b<z) (hq : q ≤ (1+t*k^2)*a+b) :
    k^2*b - ((P+t⁻¹)*z-t⁻¹*q) < 0 := by
  have hp : 0<P+t⁻¹ := add_pos_of_nonneg_of_pos ((sq_nonneg k).trans hk) (inv_pos.mpr ht)
  have hp' := mul_lt_mul_of_pos_left hz hp
  have hq' := mul_le_mul_of_nonneg_left hq (inv_pos.mpr ht).le
  have he : t⁻¹*(t*k^2*a)=k^2*a := by field_simp
  nlinarith only [hp',hq',he,mul_le_mul_of_nonneg_right hk (add_nonneg ha hb)]

theorem Step.local (s : Step u d f V t) {r k a : ℝ} (ht : 0<t)
    (hk : 0≤k) (ha : 0≤a) (hV : ∀ x ∈ Ioo (0:ℝ) 1, x<2*r → k^2≤V x)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, u x ≤ 1)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ (1+t*k^2)*a+wall k r x) :
    ∀ x ∈ Icc (0:ℝ) 1, u x ≤ a+wall k r x := by
  have hw (x : ℝ) : 0<wall k r x := exp_pos _
  have h := UV.ExpandedRadialOperator.scalar_barrier_principle (h:=1) (fun x => a+wall k r x-u x)
    (fun x => k*wall k r x-d x) ((continuous_const.add
      (continuous_iff_continuousAt.mpr fun x => (wall_gradient k r x).continuousAt)).sub s.cont).continuousOn
    (by dsimp only; rw [s.zero,sub_zero]; exact add_nonneg ha (hw _).le)
    (by dsimp only; rw [s.one,sub_zero]; exact add_nonneg ha (hw _).le)
    (fun x hx => ((wall_gradient k r x).const_add a).sub (s.ode x hx).1)
    (fun x hx hn => by
      have hx' := Ioo_subset_Icc_self hx
      have hz := sub_neg.mp hn
      have hxr : x<2*r := by
        by_contra! h
        have h1 : 1 ≤ wall k r x := one_le_exp_iff.mpr (mul_nonneg hk (sub_nonneg.mpr h))
        linarith only [ha,h1,hz,hu x hx']
      refine ⟨_,step_estimate (hV x hx hxr) ha (hw x).le ht hz (hf x hx'),?_⟩
      rw [sq,mul_assoc k k]
      exact ((wall_gradient k r x).const_mul k).sub (s.ode x hx).2)
  exact fun x hx => sub_nonneg.mp (h x hx)


def rate (J : AngularCharge) (r : ℝ) := |((J:ℤ):ℝ)|/(16*r^4)

theorem rate_sq (J : AngularCharge) (r : ℝ) :
    rate J r ^ 2 = ((J:ℤ):ℝ)^2/(256*r^8) := by
  rw [rate,div_pow,sq_abs,mul_pow,←pow_mul]
  norm_num

theorem local_potential (J : AngularCharge) {r : ℝ} (_hr : 0<r)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hx' : x<2*r) :
    rate J r ^ 2 ≤ potential (3*angularScale J) x := by
  rw [potential,rate_sq,show 3*angularScale J=|((J:ℤ):ℝ)| by unfold angularScale; ring,sq_abs]
  have h := hx.1
  refine le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
  exact (pow_le_pow_left₀ h.le hx'.le 8).trans_eq (by ring)

def stepOp {J : AngularCharge} (b : ChargedBasis J) (t : ℝ) :=
  realRadialResolvent (angularScale_pos J) b.basis (fun i => (b.energy i)⁻¹) b.eigen t

def unitVector := regularRadial (fun _ => 1) continuous_const

theorem iteration {J : AngularCharge} (b : ChargedBasis J) {r : ℝ} (hr : 0<r)
    (ht : 0<t) (n : ℕ) :
    ∃ f : ℝ → ℝ, ∃ hf : Continuous f, (stepOp b t)^[n] unitVector = regularRadial f hf ∧
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ 1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ resolventCoefficient (rate J r ^2) t ^ n + wall (rate J r) r x) := by
  let k := rate J r
  have hk : 0≤k := by dsimp [k,rate]; positivity
  induction n with
  | zero =>
    exact ⟨_,continuous_const,rfl,fun _ _ => le_rfl,fun x _ => by
      rw [pow_zero]; exact le_add_of_nonneg_right (exp_pos _).le⟩
  | succ n ih =>
    obtain ⟨f,hf,hn,h1,hf'⟩ := ih
    obtain ⟨u,d,hc,hz,ho,he,hd⟩ := charged_resolvent_continuous_ode (angularScale_pos J)
      b.basis (fun i => (b.energy i)⁻¹) b.eigen ht f hf
    have s : Step u d f (potential (3*angularScale J)) t := ⟨hc,hz,ho,hd⟩
    have hu := s.unit ht (charged_potential_nonnegative _) h1
    refine ⟨u,hc,?_,hu,s.local ht hk (pow_nonneg (resolventCoefficient_nonneg (sq_nonneg _) _) _)
      (local_potential J hr) hu ?_⟩
    · rw [Function.iterate_succ_apply',hn]
      exact Lp.ext (EventuallyEq.trans he (EventuallyEq.symm (regularRadial_coe _ hc)))
    intro x hx
    have hq : 0<1+t*k^2 := by positivity
    have hw : (1+t*k^2)*resolventCoefficient (k^2) t ^ (n+1) =
        resolventCoefficient (k^2) t ^ n := by
      rw [resolventCoefficient,max_eq_left ht.le,pow_succ' _ n,←mul_assoc,
        mul_inv_cancel₀ hq.ne',one_mul]
    rw [hw]
    exact hf' x hx

end UV.ChargedSurvival

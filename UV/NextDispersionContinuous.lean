import UV.NextDispersionNodes
import Mathlib.Topology.Algebra.Polynomial

/-! On compact positive intervals, the absolute dispersion integral is
controlled by its values at finitely many positive nodes. No separate
integrability of either the local subtraction or the bare resolvent is used. -/
noncomputable section
open MeasureTheory Finset Polynomial Filter
open scoped Topology
namespace UV.DispersionNodes

variable {N : ℕ} {ρ : Measure ℝ}

theorem sample_injective : Function.Injective (@sample N) := by
  intro i j h
  exact Fin.ext (by exact_mod_cast add_right_cancel (show (i.val:ℝ)+1 = (j.val:ℝ)+1 from h))

private theorem subtracted_interpolation
    (P : ℝ → ℝ[X]) {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) (hP : (P s).degree < N) :
    subtracted P s x = ∑ i : Fin (N+1),
      (Lagrange.basis univ sample i).eval x *
        ((s + sample i)/(s+x) * subtracted P s (sample i)) := by
  let q := 1 - (C s + X) * P s
  have hq : q.degree < ↑(#(univ : Finset (Fin (N+1)))) := by
    simp only [card_univ,Fintype.card_fin]
    refine (degree_sub_le _ _).trans_lt (max_lt (by rw [degree_one]; exact_mod_cast Nat.succ_pos N) ?_)
    have ha : (C s + X).degree ≤ 1 :=
      (degree_add_le _ _).trans (max_le (degree_C_le.trans (by norm_num)) degree_X.le)
    refine (degree_mul_le _ _).trans_lt (lt_of_le_of_lt (add_le_add_right ha _) ?_)
    rw [Nat.cast_succ, add_comm (N : WithBot ℕ)]
    exact WithBot.add_lt_add_left (by simp) hP
  have he := congrArg (fun p : ℝ[X] => p.eval x)
    (Lagrange.eq_interpolate sample_injective.injOn hq)
  have he' (z : ℝ) (hz : 0 < z) : q.eval z = (s+z) * subtracted P s z := by
    simp only [q,subtracted,eval_sub,eval_one,eval_mul,eval_add,eval_C,eval_X,
      mul_sub,mul_inv_cancel₀ (by positivity : s+z ≠ 0)]
  simp only [Lagrange.interpolate, LinearMap.coe_mk, AddHom.coe_mk, eval_finset_sum,
    eval_mul, eval_C] at he
  rw [he' x hx] at he
  apply mul_left_cancel₀ (by positivity : s+x ≠ 0)
  rw [he, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [he' _ (sample_pos i)]
  field_simp

private theorem ratio_bound {a x s t : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (hs : 0 ≤ s) (ht : 0 < t) (v : ℝ) :
    ‖(s+t)/(s+x)*v‖ ≤ (1+t/a)*|v| := by
  have hx' := ha.trans_le hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < (s+t)/(s+x))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hx ht.le]

private theorem ratio_integrable (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) {f : ℝ → ℝ} (hf : Integrable f ρ) :
    Integrable (fun s => (s+t)/(s+x)*f s) ρ := by
  refine (hf.abs.const_mul (1+t/x)).mono' ?_ ?_
  · exact (show Measurable (fun s : ℝ => (s+t)/(s+x)) by fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · exact hs.mono fun _ h => ratio_bound hx le_rfl h ht _

private theorem ratio_continuous (hs : ∀ᵐ s ∂ρ, 0 ≤ s) {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf : Integrable f ρ) :
    ContinuousOn (fun x => ∫ s, (s+t)/(s+x)*f s ∂ρ) (Set.Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound:=fun s => (1+t/(x/2))*|f s|)
  · filter_upwards [Ioi_mem_nhds hx'] with y hy
    exact (ratio_integrable hs ht hy hf).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self hx')] with y hy
    exact hs.mono fun _ h => ratio_bound (half_pos hx') (le_of_lt hy) h ht _
  · exact hf.abs.const_mul _
  · filter_upwards [hs] with s h
    exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by change s+x ≠ 0; positivity)).mul continuousAt_const

/-- Continuity follows from degree and integrability alone. The polynomial
obtained by clearing the single resolvent denominator interpolates exactly. -/
theorem dispersion_continuous (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (p : ℝ[X]) (P : ℝ → ℝ[X]) (hP : ∀ᵐ s ∂ρ, (P s).degree < N)
    (hi : ∀ i : Fin (N+1), Integrable (fun s => subtracted P s (sample i)) ρ) :
    ContinuousOn (fun x => p.eval x + ∫ s, subtracted P s x ∂ρ) (Set.Ioi 0) := by
  apply p.continuousOn.add
  have hc := continuousOn_finset_sum univ (fun i _ =>
    (Lagrange.basis univ sample i).continuousOn.mul
      (ratio_continuous hs (sample_pos i) (hi i)))
  apply hc.congr
  intro x hx
  have he := integral_congr_ae (μ:=ρ) (f:=fun s => subtracted P s x)
    ((hs.and hP).mono fun s h => subtracted_interpolation P h.1 hx h.2)
  refine he.trans ?_
  rw [integral_finset_sum univ (fun i _ =>
    (ratio_integrable hs (sample_pos i) hx (hi i)).const_mul _)]
  simp only [integral_const_mul]

theorem subtracted_integrable (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (P : ℝ → ℝ[X]) (hP : ∀ᵐ s ∂ρ, (P s).degree < N)
    (hi : ∀ i : Fin (N+1), Integrable (fun s => subtracted P s (sample i)) ρ)
    {x : ℝ} (hx : 0 < x) : Integrable (fun s => subtracted P s x) ρ := by
  have he : (fun s => subtracted P s x) =ᵐ[ρ] _ :=
    (hs.and hP).mono fun s h => subtracted_interpolation P h.1 hx h.2
  exact (integrable_finset_sum univ (fun i _ =>
    (ratio_integrable hs (sample_pos i) hx (hi i)).const_mul
      ((Lagrange.basis univ sample i).eval x))).congr he.symm

/-- From positive spectral weight on a single finite band and finitely many
local subtractions to the undamped finite-sample bound and the absolute
Hessian shell estimate of the manuscript. The subtraction polynomial inside
the spectral integral may vary arbitrarily with s subject to the degree
bound and integrability of the subtracted values. -/
theorem band_shell (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (p : ℝ[X]) (hp : p.degree < N) (P : ℝ → ℝ[X]) (hP : ∀ᵐ s ∂ρ, (P s).degree < N)
    (hi : ∀ i : Fin (N+1), Integrable (fun s => subtracted P s (sample i)) ρ)
    {a b : ℝ} (hb : 0 ≤ b) (hm : 0 < ρ.real (Set.Icc a b)) :
    let F := fun x => p.eval x + ∫ s, subtracted P s x ∂ρ
    ∃ c : ℝ, 0 < c ∧ ∀ Y : ℝ, 0 < Y → b ≤ Y →
      c / Y ≤ (∑ i : Fin (N+1), |F (Y * sample i)|) ∧
      c / ((N:ℝ)+1) * Y ≤ ∫ x in Set.Icc Y (2*((N:ℝ)+1)*Y), |x * F x| := by
  intro F
  have h (R : ℝ) (hr : 0 < R) :
      ρ.real (Set.Icc a b) / (∏ i : Fin (N+1), (b+R*sample i)) ≤
        (-1:ℝ)^N * dd (fun i : Fin (N+1) => R*sample i) F := by
    let y := fun i : Fin (N+1) => R*sample i
    have hy : ∀ i, 0 < y i := fun i => mul_pos hr (sample_pos i)
    have hinj : Function.Injective y := fun _ _ h => sample_injective (mul_left_cancel₀ hr.ne' h)
    obtain ⟨hint,he⟩ := dispersion y hinj hy ρ hs p hp P hP
      (fun i => subtracted_integrable hs P hP hi (hy i))
    exact (lower y hy ρ hs a hb hint).trans_eq he.symm
  obtain ⟨c,hc,hl⟩ := sample_lower sample sample_pos hb hm h
  refine ⟨c,hc,fun Y hY hby => ⟨hl Y hY hby, ?_⟩⟩
  exact absolute_shell (dispersion_continuous hs p P hP hi) hY
    (fun R hR => hl R (hY.trans_le hR.1) (hby.trans hR.1))

end UV.DispersionNodes

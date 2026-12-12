import UV.NextInclusiveBall
import UV.ContinuationSewingDifference

/-! Finite differences of a positive subtracted scalar Stieltjes law. -/
noncomputable section
namespace UV.Inclusive
open MeasureTheory Filter Set ContinuationSewing RevisionSpectrum
open scoped Topology ENNReal

def scalar (ρ : Measure ℝ) (g : ℝ → Polynomial ℝ) (P : Polynomial ℝ) (x : ℝ) :=
  P.eval x + ∫ s, (s+x)⁻¹ - (g s).eval x ∂ρ

def diffKernel (n : ℕ) (x s : ℝ) :=
  ((n.factorial : ℝ)*x^(n+1)) / ∏ j ∈ Finset.range (n+1), (s+((j:ℝ)+1)*x)

theorem scalar_difference (ρ : Measure ℝ) (g : ℝ → Polynomial ℝ) (P : Polynomial ℝ)
    (n : ℕ) (hs : ∀ᵐ s ∂ρ, 0 ≤ s) (hg : ∀ᵐ s ∂ρ, (g s).natDegree < n)
    (hP : P.natDegree < n)
    (hf : ∀ y > 0, Integrable (fun s => (s+y)⁻¹ - (g s).eval y) ρ)
    (x : ℝ) (hx : 0 < x) :
    Integrable (diffKernel n x) ρ ∧
      x * |reciprocalDiff x n (scalar ρ g P) x| = ∫ s, diffKernel n x s ∂ρ := by
  obtain ⟨hi,heq⟩ := reciprocalDiff_integral ρ
    (fun y s => (s+y)⁻¹ - (g s).eval y) hx.le
    (fun y hy => hf y (hx.trans_le hy)) n x le_rfl
  have hcomp : (fun s => x * reciprocalDiff x n (fun y => (s+y)⁻¹ - (g s).eval y) x)
      =ᵐ[ρ] diffKernel n x := by
    filter_upwards [hs,hg] with s hsp hgp
    have hmul : (fun y => (s+y)⁻¹ - (g s).eval y) =
        (fun y => (s+y)⁻¹ + (-1) * (g s).eval y) := by funext y; ring
    rw [hmul,reciprocalDiff_add,reciprocalDiff_mul,
      reciprocalDiff_polynomial (g s) x x hgp,mul_zero,add_zero,
      reciprocalDiff_inv s x x (by positivity) hx.le]
    have h (j : ℕ) : s+x+(j:ℝ)*x = s+((j:ℝ)+1)*x := by ring
    simp_rw [h]
    unfold diffKernel
    ring
  refine ⟨(hi.const_mul _).congr hcomp,?_⟩
  have hp : 0 ≤ ∫ s, diffKernel n x s ∂ρ := by
    apply integral_nonneg_of_ae
    filter_upwards [hs] with s hsp
    unfold diffKernel
    positivity
  unfold scalar
  rw [reciprocalDiff_add,reciprocalDiff_polynomial P x x hP,zero_add,
    heq]
  nth_rw 1 [←abs_of_pos hx]
  rw [←abs_mul,←integral_const_mul,integral_congr_ae hcomp,abs_of_nonneg hp]

theorem scalar_diff_bound {D : ℝ → ℝ} (hd : ∀ x > 0, 0 ≤ D x ∧ D x ≤ 1/x)
    {x : ℝ} (hx : 0 < x) (n : ℕ) {y : ℝ} (hy : x ≤ y) :
    x * |reciprocalDiff x n D y| ≤ 2^n := by
  induction n generalizing y with
  | zero =>
    rw [reciprocalDiff,pow_zero,abs_of_nonneg (hd y (hx.trans_le hy)).1]
    exact (mul_le_mul_of_nonneg_left ((hd y (hx.trans_le hy)).2.trans
      (one_div_le_one_div_of_le hx hy)) hx.le).trans_eq (by field_simp)
  | succ n ih =>
    rw [reciprocalDiff,pow_succ]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hx.le).trans
    rw [mul_add]
    linarith [ih hy,ih (show x ≤ y+x by linarith)]


theorem scalar_finite (ρ : Measure ℝ) (g : ℝ → Polynomial ℝ) (P : Polynomial ℝ)
    (n : ℕ) (hs : ∀ᵐ s ∂ρ, 0 ≤ s) (hg : ∀ᵐ s ∂ρ, (g s).natDegree < n)
    (hP : P.natDegree < n)
    (hf : ∀ y > 0, Integrable (fun s => (s+y)⁻¹ - (g s).eval y) ρ)
    (hd : ∀ x > 0, 0 ≤ scalar ρ g P x ∧ scalar ρ g P x ≤ 1/x) :
    IsFiniteMeasure ρ := by
  let a := fun i : ℕ => (i:ℝ)+1
  have ha (i : ℕ) : 0 < a i := by unfold a; positivity
  let b := (n.factorial:ℝ) / ∏ j ∈ Finset.range (n+1), a j
  have hb : 0 < b := div_pos (by positivity) (Finset.prod_pos fun i _ => ha i)
  have ht : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      tendsto_natCast_atTop_atTop
  let G := fun i s => ENNReal.ofReal (diffKernel n (a i) s)
  have lim (s : ℝ) : liminf (fun i => G i s) atTop = ENNReal.ofReal b := by
    have hv (j : ℕ) : Tendsto (fun i => s / a i + a j) atTop (𝓝 (a j)) := by
      simpa using (tendsto_const_nhds.div_atTop ht (a := s)).add (tendsto_const_nhds (x := a j))
    have hprod := tendsto_finset_prod (Finset.range (n+1)) (fun j _ => hv j)
    have ht' : Tendsto (fun i => diffKernel n (a i) s) atTop (𝓝 b) := by
      apply (tendsto_const_nhds.div hprod (Finset.prod_pos fun i _ => ha i).ne').congr'
      refine .of_forall fun i => ?_
      have he (j : ℕ) : s/a i + a j = (s + ((j:ℝ)+1)*a i)/a i := by
        rw [add_div,mul_div_cancel_right₀ _ (ha i).ne']
      change (n.factorial:ℝ) / (∏ j ∈ Finset.range (n+1), (s/a i + a j)) = diffKernel n (a i) s
      simp_rw [he]
      rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,div_div_eq_mul_div]
      rfl
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht').liminf_eq
  have h := lintegral_liminf_le (μ := ρ) (f := G)
    (by intro i; unfold G diffKernel; fun_prop)
  simp_rw [lim] at h
  rw [lintegral_const] at h
  have hu (i : ℕ) : (∫⁻ s, G i s ∂ρ) ≤ ENNReal.ofReal (2^n) := by
    obtain ⟨hi,he⟩ := scalar_difference ρ g P n hs hg hP hf _ (ha i)
    unfold G
    have hp : ∀ᵐ s ∂ρ, 0 ≤ diffKernel n (a i) s := by
      filter_upwards [hs] with s hsp
      have := ha i
      unfold diffKernel
      positivity
    rw [←ofReal_integral_eq_lintegral_ofReal hi hp,←he]
    exact ENNReal.ofReal_le_ofReal (scalar_diff_bound hd (ha i) n le_rfl)
  have hu' := h.trans (liminf_le_liminf (Eventually.of_forall hu))
  rw [liminf_const] at hu'
  constructor
  by_contra! hh
  rw [top_le_iff.mp hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne'] at hu'
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hu')

end UV.Inclusive

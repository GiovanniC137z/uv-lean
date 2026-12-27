import UV.ZeroChargeGrowth
import UV.ZeroHeatSmooth
import UV.CompletionDiracMaxwellClosedCoefficients
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Equality of electric Taylor jets for finite determinants. Every
matrix entry can be replaced by its Taylor polynomial through the
requested order, without an analyticity assumption on the real field. -/

noncomputable section
open UV.WilsonCharge UV.BoundedHop UV.ChargeGrowth UV.ExpandedFredholm
open Matrix Polynomial
open scoped ContDiff
namespace UV.CellSpectrum

def response (f : ℝ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / (n.factorial : ℂ)

def Matches (n : ℕ) (f : ℝ → ℂ) (p : ℂ[X]) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k, k ≤ n → response f k = p.coeff k

theorem polynomial_response (p : ℂ[X]) (n : ℕ) :
    response (fun t : ℝ => p.eval (t:ℂ)) n = p.coeff n := by
  unfold response
  simp only [real_slice_derivs p.differentiable,Complex.ofReal_zero]
  exact complex_polynomial_taylor_coefficient p n

theorem matches_derivative {n : ℕ} {f : ℝ → ℂ} {p : ℂ[X]} (h : Matches n f p)
    {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k f 0 = iteratedDeriv k (fun t : ℝ => p.eval (t:ℂ)) 0 := by
  have he := (h.2 k hk).trans (polynomial_response p k).symm
  have hn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simpa only [response,div_mul_cancel₀ _ hn] using congrArg (fun z => z * (k.factorial:ℂ)) he

variable {K : Type} [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem simultaneous (F : K → K → ℝ → ℂ) (hf : ∀ i j, ContDiff ℝ ∞ (F i j)) :
    ContDiff ℝ ∞ (fun t i j => F i j t) ∧
      ∀ k, iteratedDeriv k (fun t i j => F i j t) = fun t i j => iteratedDeriv k (F i j) t := by
  let Y (k : ℕ) (t : ℝ) (i j : K) := iteratedDeriv k (F i j) t
  have hd (k : ℕ) (t : ℝ) : HasDerivAt (Y k) (Y (k+1) t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simp only [Y,iteratedDeriv_succ]
    exact (diff_at_order (hf i j) k t).hasDerivAt
  simpa only [Y,iteratedDeriv_zero] using iterated_family Y hd

def polyDet (M : K → K → ℂ) := (Matrix.of M).det

theorem polyDet_smooth : ContDiff ℝ ∞ (polyDet (K:=K)) := by
  unfold polyDet
  simp only [Matrix.det_apply,Matrix.of_apply,Units.smul_def,zsmul_eq_mul]
  fun_prop

theorem determinant_congruence {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℂ} (hg : ContDiff ℝ ∞ G) {f g : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ g) (n : ℕ)
    (he : ∀ k, k ≤ n → iteratedDeriv k f 0 = iteratedDeriv k g 0) :
    response (G ∘ f) n = response (G ∘ g) n := by
  have h0 : f 0 = g 0 := by simpa only [iteratedDeriv_zero] using he 0 (Nat.zero_le _)
  unfold response
  congr 1
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (n:=n) _ _ le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition (n:=n) _ _ le_rfl,h0]
  · apply Finset.sum_congr rfl
    intro c _
    exact congrArg _ (funext fun j => he _ (c.partSize_le j))
  all_goals first | exact (contDiff_infty.mp hg _).contDiffAt |
    exact (contDiff_infty.mp hf _).contDiffAt | exact (contDiff_infty.mp hh _).contDiffAt

theorem determinant_response (A : ℝ → Matrix K K ℂ) (P : Matrix K K ℂ[X]) (n : ℕ)
    (h : ∀ i j, Matches n (fun t => A t i j) (P i j)) :
    response (fun t => (A t).det) n = P.det.coeff n := by
  let f := fun t : ℝ => fun i j => A t i j
  let g := fun t : ℝ => fun i j => (P i j).eval (t:ℂ)
  have hp (i j) : ContDiff ℝ ∞ (fun t : ℝ => (P i j).eval (t:ℂ)) :=
    (((P i j).differentiable.contDiff (n:=∞)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  obtain ⟨hF,hf⟩ := simultaneous (fun i j t => A t i j) (fun i j => (h i j).1)
  obtain ⟨hG,hg⟩ := simultaneous (fun i j (t : ℝ) => (P i j).eval (t:ℂ)) hp
  have he (k : ℕ) (hk : k ≤ n) : iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
    unfold f g
    rw [hf,hg]
    exact funext fun i => funext fun j => matches_derivative (h i j) hk
  have hd : polyDet ∘ g = fun t : ℝ => P.det.eval (t:ℂ) :=
    funext fun t => ((Polynomial.evalRingHom (t:ℂ)).map_det P).symm
  exact (determinant_congruence polyDet_smooth hF hG n he).trans
    (by rw [show polyDet ∘ (fun t i j => (P i j).eval ((t:ℝ):ℂ)) = _ from hd]; exact polynomial_response _ _)

end UV.CellSpectrum
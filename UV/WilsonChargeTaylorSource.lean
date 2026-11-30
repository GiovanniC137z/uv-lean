import UV.WilsonChargeWeightDerivative
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! A complex polynomial matched to the finite real jet of a source. This
allows charge derivatives to be computed by a holomorphic auxiliary
variable even for a source that is only smooth in the real charge. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Set Finset
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def sourceTaylor (f : ℝ→E) (x : ℝ) (n : ℕ) (z : ℂ) : E :=
  ∑ k∈range (n+1), (((k.factorial:ℂ)⁻¹)*z^k) • iteratedDeriv k f x

theorem source_taylor_holo (f : ℝ→E) (x : ℝ) (n : ℕ) :
    Differentiable ℂ (sourceTaylor f x n) := by unfold sourceTaylor; fun_prop

theorem source_taylor_joint {f : ℝ→E} (hf : ContDiff ℝ (⊤:ℕ∞) f) (n : ℕ) :
    Continuous (fun p : ℝ × ℂ => sourceTaylor f p.1 n p.2) := by
  apply continuous_finset_sum
  intro k _
  exact ((continuous_const.mul (continuous_snd.pow k)).smul ((hf.continuous_iteratedDeriv k (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).comp continuous_fst))

set_option maxHeartbeats 720000 in
theorem source_taylor_along {J : Type*} {l : Filter J} {t : J→ℝ} {x : ℝ}
    {f : ℝ→E} (hf : ContDiff ℝ (⊤:ℕ∞) f) (n : ℕ) (z : ℂ) (hx : Tendsto t l (𝓝 x)) :
    Tendsto (fun p : J × ℂ => sourceTaylor f (t p.1) n p.2) (l ×ˢ 𝓝 z) (𝓝 (sourceTaylor f x n z)) := by
  have time : Tendsto (fun p : J × ℂ => t p.1) (l ×ˢ 𝓝 z) (𝓝 x) := hx.comp tendsto_fst
  have pair : Tendsto (fun p : J × ℂ => (t p.1,p.2)) (l ×ˢ 𝓝 z) (𝓝 (x,z)) := time.prodMk_nhds tendsto_snd
  have kernel : Tendsto (fun q : ℝ × ℂ => sourceTaylor f q.1 n q.2) (𝓝 (x,z)) (𝓝 (sourceTaylor f x n z)) :=
    (source_taylor_joint (f:=f) hf n).tendsto (x,z)
  have composed := kernel.comp pair
  exact composed

theorem source_taylor_real (f : ℝ→E) (x : ℝ) (n : ℕ) (v : ℝ) :
    sourceTaylor f x n v=taylorWithinEval f n univ x (x+v) := by
  simp only [sourceTaylor,taylor_within_apply,add_sub_cancel_left,iteratedDerivWithin_univ]
  apply sum_congr rfl
  intro i _
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.coe_smul]

private theorem real_taylor_derivs (f : ℝ→E) (x : ℝ) (n k : ℕ) (le : k≤n) :
    iteratedDeriv k (taylorWithinEval f n univ x) x=iteratedDeriv k f x := by
  induction k generalizing f n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have id : deriv (taylorWithinEval f (n+1) univ x)=taylorWithinEval (deriv f) n univ x := by
        funext t
        simpa only [derivWithin_univ] using (hasDerivAt_taylorWithinEval_succ (s:=univ) (x₀:=x) (x:=t) f n).deriv
      rw [iteratedDeriv_succ',id,iteratedDeriv_succ']
      exact ih _ _ (by omega)

private theorem real_jet_derivs (f : ℝ→E) (x : ℝ) (n k : ℕ) (le : k≤n) :
    iteratedDeriv k (fun v : ℝ => sourceTaylor f x n v) 0=iteratedDeriv k f x := by
  simp only [source_taylor_real,iteratedDeriv_comp_const_add,add_zero]
  exact real_taylor_derivs f x n k le

theorem real_slice_derivs {F : ℂ→ℂ} (h : Differentiable ℂ F) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F t)=fun t : ℝ => iteratedDeriv n F (t:ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    have hol := ((h.contDiff (n:=((n+1:ℕ):WithTop ℕ∞))).differentiable_iteratedDeriv' n)
    simp only [iteratedDeriv_succ,ih]
    exact ((hol (t:ℂ)).hasDerivAt.comp_ofReal).deriv

/-- Computing a real order-n response uses only that same real jet of
the source. Its complex Taylor polynomial is tested at the origin. -/
theorem real_response_as_jet [CompleteSpace E] {G : E→ℂ} (g : ContDiff ℝ (⊤:ℕ∞) G)
    {f : ℝ→E} (h : ContDiff ℝ (⊤:ℕ∞) f) (x : ℝ) (n : ℕ)
    (hol : Differentiable ℂ (G ∘ sourceTaylor f x n)) :
    iteratedDeriv n (G ∘ f) x=iteratedDeriv n (G ∘ sourceTaylor f x n) (0:ℂ) := by
  let P := fun v : ℝ => sourceTaylor f x n v
  have p : ContDiff ℝ (⊤:ℕ∞) P :=
    (((source_taylor_holo f x n).contDiff (n:=(⊤:ℕ∞))).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have p0 : P 0=f x := by simpa [P] using real_jet_derivs f x n 0 (Nat.zero_le _)
  have eq : iteratedDeriv n (G ∘ f) x=iteratedDeriv n (G ∘ P) (0:ℝ) := by
    rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (n:=n) _ _ le_rfl,
      iteratedDeriv_vcomp_eq_sum_orderedFinpartition (n:=n) _ _ le_rfl,p0]
    · apply sum_congr rfl; intro c _
      exact congrArg _ (funext fun j => (real_jet_derivs f x n _ (c.partSize_le j)).symm)
    all_goals first | exact (contDiff_infty.mp g _).contDiffAt | exact (contDiff_infty.mp p _).contDiffAt | exact (contDiff_infty.mp h _).contDiffAt
  exact eq.trans (by simpa only [Complex.ofReal_zero] using congrFun (real_slice_derivs hol n) 0)

end UV.WilsonCharge

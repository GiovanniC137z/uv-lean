import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Continuity of every real derivative of a normalized complex response
when the numerator and the real partition have convergent derivatives. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Set
open scoped Topology
private theorem d_pair (A : ℝ→ℂ) (D : ℝ→ℝ) (ha : ContDiff ℝ (⊤:ℕ∞) A) (hd : ContDiff ℝ (⊤:ℕ∞) D) (n : ℕ) :
    iteratedDeriv n (fun e => (A e,D e))=fun e => (iteratedDeriv n A e,iteratedDeriv n D e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ,iteratedDeriv_succ]
    funext x
    have ord := ENat.natCast_lt_of_coe_top_le_withTop le_rfl n
    exact (((ha.differentiable_iteratedDeriv n ord x).hasDerivAt).prodMk
      ((hd.differentiable_iteratedDeriv n ord x).hasDerivAt)).deriv

theorem quotient_derivative_limit {ι : Type*} (l : Filter ι) {A : ℝ→ℂ} {D : ℝ→ℝ} {a : ι→ℝ→ℂ} {d : ι→ℝ→ℝ}
    (hA : ContDiff ℝ (⊤:ℕ∞) A) (hD : ContDiff ℝ (⊤:ℕ∞) D)
    (ha : ∀ s,ContDiff ℝ (⊤:ℕ∞) (a s)) (hd : ∀ s,ContDiff ℝ (⊤:ℕ∞) (d s))
    (x : ℝ) (pD : D x≠0)
    (ca : ∀ k,Tendsto (fun s => iteratedDeriv k (a s) x) l (𝓝 (iteratedDeriv k A x)))
    (cd : ∀ k,Tendsto (fun s => iteratedDeriv k (d s) x) l (𝓝 (iteratedDeriv k D x))) (n : ℕ) :
    Tendsto (fun s => iteratedDeriv n (fun e => a s e/d s e) x) l (𝓝 (iteratedDeriv n (fun e => A e/D e) x)) := by
  let H := fun z : ℂ × ℝ => z.1/z.2
  let v := fun e => (A e,D e)
  let vs := fun s e => (a s e,d s e)
  have hH (z : ℂ × ℝ) (hz : z.2≠0) : ContDiffAt ℝ (⊤:ℕ∞) H z := by
    simpa only [H,div_eq_mul_inv] using (contDiffAt_fst (𝕜:=ℝ) (n:=(⊤:ℕ∞)) (p:=z)).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_snd).inv (Complex.ofReal_ne_zero.mpr hz))
  have jet (k) : Tendsto (fun s => iteratedDeriv k (vs s) x) l (𝓝 (iteratedDeriv k v x)) := by
    simp only [vs,v,d_pair _ _ hA hD,d_pair _ _ (ha _) (hd _)]
    exact (ca k).prodMk_nhds (cd k)
  have cj (k) := ENat.natCast_lt_of_coe_top_le_withTop le_rfl k
  change Tendsto (fun s => iteratedDeriv n (H ∘ vs s) x) l (𝓝 (iteratedDeriv n (H ∘ v) x))
  have vx : ContDiffAt ℝ (⊤:ℕ∞) v x := (hA.prodMk hD).contDiffAt
  have vsx s : ContDiffAt ℝ (⊤:ℕ∞) (vs s) x := ((ha s).prodMk (hd s)).contDiffAt
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (hH _ pD) vx (cj n).le]
  have lim : Tendsto (fun s => ∑ c : OrderedFinpartition n,
      iteratedFDeriv ℝ c.length H (vs s x) (fun j => iteratedDeriv (c.partSize j) (vs s) x)) l
      (𝓝 (∑ c : OrderedFinpartition n,iteratedFDeriv ℝ c.length H (v x) (fun j => iteratedDeriv (c.partSize j) v x))) := by
    apply tendsto_finset_sum
    intro c _
    exact (((hH _ pD).differentiableAt_iteratedFDeriv (cj c.length)).continuousAt.tendsto.comp (jet 0)).eval
      (tendsto_pi_nhds.mpr fun j => jet (c.partSize j))
  apply lim.congr'
  filter_upwards [(cd 0).eventually_ne pD] with s hs
  exact (iteratedDeriv_vcomp_eq_sum_orderedFinpartition (hH _ hs) (vsx s) (cj n).le).symm
end UV.WilsonCharge

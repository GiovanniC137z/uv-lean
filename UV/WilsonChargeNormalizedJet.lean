import UV.WilsonChargeElectricProbes
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

/-! Normalizing by the same positive Wilson partition at every electric
order. The inverse partition keeps the exact alternating signs and
factorials of the vacuum subtractions. -/
noncomputable section
namespace UV.WilsonCharge
open Finset

def reciprocalPartitionOrder (D : ℕ→ℝ) (k : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition k,(∏ j,D (c.partSize j)) *
    ((-1:ℝ)^c.length*(c.length.factorial:ℝ)*D 0^(-1-(c.length:ℤ)))

def normalizedElectricOrder (A : ℕ→ℂ) (D : ℕ→ℝ) (k : ℕ) :=
  placeMarks (fun b : Bool => if b then A else fun j => (reciprocalPartitionOrder D j:ℂ)) k 0

private theorem reciprocal_orders (P : ℝ→ℝ) (sm : ContDiff ℝ (⊤:ℕ∞) P) (x : ℝ) (nz : P x≠0) (k : ℕ) :
    iteratedDeriv k (fun e => (P e)⁻¹) x=reciprocalPartitionOrder (fun j => iteratedDeriv j P x) k := by
  let g := fun t : ℝ => 1/t
  have hg : ContDiffAt ℝ k g (P x) := by exact contDiffAt_const.div contDiffAt_id nz
  have v (n : ℕ) : iteratedDeriv n g (P x)=(-1:ℝ)^n*n.factorial*(P x)^(-1-(n:ℤ)) := by
    simpa only [iteratedDerivWithin_univ] using (iteratedDerivWithin_one_div (𝕜:=ℝ) n isOpen_univ (Set.mem_univ (P x)))
  rw [show (fun e => (P e)⁻¹)=g ∘ P by ext e; simp [g],iteratedDeriv_scomp_eq_sum_orderedFinpartition hg ((contDiff_infty.mp sm k).contDiffAt) le_rfl]
  simp only [reciprocalPartitionOrder,iteratedDeriv_zero,v,smul_eq_mul]

private theorem deriv_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ→E}
    (s : ContDiff ℝ (⊤:ℕ∞) F) (p : ℕ) (e : ℝ) : HasDerivAt (iteratedDeriv p F) (iteratedDeriv (p+1) F e) e := by
  rw [iteratedDeriv_succ]
  exact ((s.differentiable_iteratedDeriv p (ENat.natCast_lt_of_coe_top_le_withTop le_rfl p)) e).hasDerivAt

/-- Every normalized response uses only the same-order-or-lower derivatives
of the numerator and the common positive vacuum. -/
theorem normalized_electric_response (A : ℝ→ℂ) (P : ℝ→ℝ)
    (sa : ContDiff ℝ (⊤:ℕ∞) A) (sp : ContDiff ℝ (⊤:ℕ∞) P) (pos : ∀ e,0<P e) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun e => A e/(P e:ℂ)) x =
      normalizedElectricOrder (fun j => iteratedDeriv j A x) (fun j => iteratedDeriv j P x) k := by
  let V := fun e => (P e)⁻¹
  have sv : ContDiff ℝ (⊤:ℕ∞) V := sp.inv (fun e => (pos e).ne')
  let Y := fun (b : Bool) (i : ℕ) (e : ℝ) => if b then iteratedDeriv i A e else ((iteratedDeriv i V e:ℝ):ℂ)
  have step (b i e) : HasDerivAt (Y b i) (Y b (i+1) e) e := by
    cases b
    · exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt e (deriv_step sv i e)
    · exact deriv_step sa i e
  have same : (fun e => A e/(P e:ℂ))=fun e => ∏ b,Y b 0 e := by
    funext e
    simp [Y,V,div_eq_mul_inv]
  rw [same,scalar_product_orders Y step]
  unfold normalizedElectricOrder
  apply congrArg (fun F => placeMarks F k 0)
  funext b i
  cases b
  · exact congrArg Complex.ofReal (reciprocal_orders P sp x (pos x).ne' i)
  · rfl
end UV.WilsonCharge

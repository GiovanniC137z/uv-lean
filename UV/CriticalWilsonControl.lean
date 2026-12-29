import UV.CriticalWilsonScale

/-! Bounds with one fixed cost per derivative for linear endpoints, sums, products and finite determinants. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

variable {X E:Type} [NormedRing E] [NormedAlgebra ℝ E]

structure Control (s:X→ℝ) (f:X→ℝ→E) : Prop where
  smooth:∀ x,ContDiff ℝ ∞ (f x)
  bound:∀ n:ℕ, Price s (fun _=>1) (fun _=>univ) f n

variable {s:X→ℝ} {f g:X→ℝ→E}

theorem Control.read (h:Control s f) (n:ℕ):
    ∃ C:ℝ, 0≤C ∧ ∀ x t,‖iteratedDeriv n (f x) t‖ ≤ C*s x^n:=by
  simpa [Price] using h.bound n

theorem Control.const (s:X→ℝ) (v:E):Control s (fun _ _=>v):=by
  refine ⟨fun _=>contDiff_const,fun n=>?_⟩
  obtain ⟨C,hC,k,g⟩:=(UV.ChargeGrowth.jets_const (fun _:X=>(1:ℝ)) v).bound n
  cases n with
  | zero => exact ⟨C,hC,fun x t _=>by simpa using g x t⟩
  | succ n =>
    have he (m:ℕ) : iteratedDeriv m (fun _:ℝ=>(0:E))=(fun _=>0):=by
      induction m with
      | zero=>simp
      | succ m ih=>rw [iteratedDeriv_succ,ih];funext _;simp
    have hd:deriv (fun _:ℝ=>v)=(fun _=>0):=funext fun t=>deriv_const t v
    exact ⟨0,le_rfl,fun _ _ _=>by rw [iteratedDeriv_succ',hd,he];simp⟩

theorem Control.add (hf:Control s f) (hg:Control s g):Control s (fun x t=>f x t+g x t):=
  ⟨fun x=>(hf.smooth x).add (hg.smooth x),fun n=>
    Price.add hf.smooth hg.smooth (hf.bound n) (hg.bound n)⟩

theorem Control.mul (hf:Control s f) (hg:Control s g):Control s (fun x t=>f x t*g x t):=by
  refine ⟨fun x=>(hf.smooth x).mul (hg.smooth x),fun n=>?_⟩
  simpa only [mul_one] using price_mul (n:=n) hf.smooth hg.smooth
    (fun k _=>hf.bound k) (fun k _=>hg.bound k)

theorem Control.linear (h:Control s f) (L:E→L[ℝ]ℂ):Control s (fun x=>L ∘ f x):=by
  refine ⟨fun x=>L.contDiff.comp (h.smooth x),fun n=>?_⟩
  obtain ⟨C,hC,hb⟩:=h.bound n
  refine ⟨‖L‖*C,mul_nonneg (norm_nonneg _) hC,fun x t ht=>?_⟩
  rw [jet_apply (h.smooth x) L]
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hb x t ht)
    (norm_nonneg _)).trans_eq (by ring))

variable {J:Type}
theorem control_sum (s:X→ℝ) (t:Finset J) (F:J→X→ℝ→ℂ)
    (h:∀ i,Control s (F i)):Control s (fun x z=>∑ i∈t,F i x z):=by
  classical
  induction t using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact Control.const ..
  | insert i t hi ih => simp only [Finset.sum_insert hi];exact (h i).add ih

theorem control_prod (s:X→ℝ) (t:Finset J) (F:J→X→ℝ→ℂ)
    (h:∀ i,Control s (F i)):Control s (fun x z=>∏ i∈t,F i x z):=by
  classical
  induction t using Finset.induction_on with
  | empty=>simp only [Finset.prod_empty];exact Control.const ..
  | insert i t hi ih => simp only [Finset.prod_insert hi];exact (h i).mul ih

theorem control_det {n:ℕ} (s:X→ℝ) (A:X→ℝ→Matrix (Fin n) (Fin n) ℂ)
    (h:∀ i j,Control s (fun x t=>A x t i j)):Control s (fun x t=>(A x t).det):=by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply control_sum s _ _
  intro τ
  exact (Control.const _ _).mul (control_prod s _ _ fun i=>h _ _)


end UV.CriticalWilson

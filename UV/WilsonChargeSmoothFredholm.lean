import UV.WilsonChargeTaylorSource

/-! Smooth real dependence of the trace-restored unrestricted determinant
along a Hilbert–Schmidt source. All real derivatives commute locally
uniformly with the same finite sections. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter Set
open scoped Topology
variable {I : Type*} [DecidableEq I]
abbrev TraceKernel (I : Type*) := ℂ × HSKernel I
def restoredHS (u : TraceKernel I) := Complex.exp u.1*hsDet u.2
def restoredCut (s : Finset I) (u : TraceKernel I) := Complex.exp u.1*regularizedDet (hsSection s u.2)

theorem cut_regular (s : Finset I) : ContDiff ℂ (⊤:ℕ∞) (restoredCut s) := by
  have en (i j : I) : ContDiff ℂ (⊤:ℕ∞) (fun u : TraceKernel I => matrixEntry u.2 i j) :=
    (entryFunctional i j).contDiff.comp contDiff_snd
  have pm (S : Finset s) (f : s→TraceKernel I→ℂ) (hf : ∀ i,ContDiff ℂ (⊤:ℕ∞) (f i)) :
      ContDiff ℂ (⊤:ℕ∞) (fun u => ∏ i∈S,f i u) := by
    induction S using Finset.induction_on with
    | empty => exact contDiff_const
    | insert i S hi ih => simp only [prod_insert hi]; exact (hf i).mul ih
  change ContDiff ℂ (⊤:ℕ∞) (fun u : TraceKernel I => restoredCut s u)
  simp only [restoredCut,regularizedDet,det_apply',trace,Matrix.diag,Matrix.add_apply,hsSection,fourierSection]
  apply ContDiff.mul contDiff_fst.cexp
  apply ContDiff.mul
  · apply ContDiff.sum; intro σ _
    apply ContDiff.mul contDiff_const
    apply pm
    exact fun i => contDiff_const.add (en (σ i) i)
  · apply ContDiff.cexp
    apply ContDiff.neg
    apply ContDiff.sum
    exact fun i _ => en (i:I) i

theorem restored_cut_joint {J : Type*} {l : Filter J} {s : J→Finset I} {a : J→TraceKernel I} {b : TraceKernel I}
    (cut : Tendsto s l atTop) (conv : Tendsto a l (𝓝 b)) :
    Tendsto (fun j => restoredCut (s j) (a j)) l (𝓝 (restoredHS b)) :=
  (Complex.continuous_exp.continuousAt.tendsto.comp ((continuous_fst.tendsto b).comp conv)).mul (hs_det_joint cut ((continuous_snd.tendsto b).comp conv))

private theorem moving_jet_derivatives {J : Type*} {l : Filter J} [NeBot l] {s : J→Finset I}
    {Q : J→ℂ→TraceKernel I} {Q₀ : ℂ→TraceKernel I} (cut : Tendsto s l atTop)
    (hol : ∀ j,Differentiable ℂ (Q j))
    (joint : ∀ z,Tendsto (fun p : J × ℂ => Q p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (Q₀ z))) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun j => iteratedDeriv n (restoredCut (s j) ∘ Q j))
      (iteratedDeriv n (restoredHS ∘ Q₀)) l univ := by
  have loc : TendstoLocallyUniformlyOn (fun j => restoredCut (s j) ∘ Q j) (restoredHS ∘ Q₀) l univ := by
    apply WilsonSoft.locally_uniform_of_joint
    · intro z _
      exact restored_cut_joint cut ((joint z).comp (tendsto_id.prodMk tendsto_const_nhds))
    · intro z _; rw [nhdsWithin_univ]
      exact restored_cut_joint (cut.comp tendsto_fst) (joint z)
  have derivative (j k) : DifferentiableOn ℂ (iteratedDeriv k (restoredCut (s j) ∘ Q j)) univ := by
    have h := ((cut_regular (s j)).differentiable (by decide)).comp (hol j)
    exact (h.contDiff.differentiable_iteratedDeriv' k).differentiableOn
  induction n with
  | zero => simpa using loc
  | succ n ih =>
    simpa only [iteratedDeriv_succ,Function.comp_def] using ih.deriv (.of_forall fun j => derivative j n) isOpen_univ

def chargeResponse (f : ℝ→TraceKernel I) (n : ℕ) (x : ℝ) : ℂ :=
  iteratedDeriv n (restoredHS ∘ sourceTaylor f x n) (0:ℂ)

theorem real_cut_jet (f : ℝ→TraceKernel I) (hf : ContDiff ℝ (⊤:ℕ∞) f) (n : ℕ) (s : Finset I) (x : ℝ) :
    iteratedDeriv n (restoredCut s ∘ f) x = iteratedDeriv n (restoredCut s ∘ sourceTaylor f x n) (0:ℂ) :=
  real_response_as_jet ((cut_regular s).restrict_scalars ℝ) hf x n
    (((cut_regular s).differentiable (by decide)).comp (source_taylor_holo f x n))

private theorem response_along {f : ℝ→TraceKernel I} (hf : ContDiff ℝ (⊤:ℕ∞) f) (n : ℕ) {J : Type*} {l : Filter J} [NeBot l] {s : J→Finset I} {t : J→ℝ} {x : ℝ}
    (hs : Tendsto s l atTop) (hx : Tendsto t l (𝓝 x)) :
    Tendsto (fun j => iteratedDeriv n (restoredCut (s j) ∘ f) (t j)) l (𝓝 (chargeResponse f n x)) := by
  let Q := fun j => sourceTaylor f (t j) n
  have joint (z : ℂ) : Tendsto (fun p : J × ℂ => Q p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (sourceTaylor f x n z)) :=
    source_taylor_along hf n z hx
  simpa only [real_cut_jet f hf] using
    (moving_jet_derivatives hs (fun j => source_taylor_holo f (t j) n) joint n).tendsto_at (a:=0) (mem_univ _)

theorem smooth_response_cutoffs {f : ℝ→TraceKernel I} (hf : ContDiff ℝ (⊤:ℕ∞) f) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (restoredCut s ∘ f)) (chargeResponse f n) atTop univ := by
  apply WilsonSoft.locally_uniform_of_joint
  · intro x _
    exact response_along hf n (l:=(atTop : Filter (Finset I))) (s:=id) (t:=fun _ => x) tendsto_id tendsto_const_nhds
  · intro x _; rw [nhdsWithin_univ]
    exact response_along hf n (l:=(atTop : Filter (Finset I)) ×ˢ 𝓝 x) (s:=Prod.fst) (t:=Prod.snd) tendsto_fst tendsto_snd

theorem smooth_restored_weight {f : ℝ→TraceKernel I} (hf : ContDiff ℝ (⊤:ℕ∞) f) :
    ContDiff ℝ (⊤:ℕ∞) (restoredHS ∘ f) ∧
      (∀ n : ℕ,iteratedDeriv n (restoredHS ∘ f)=chargeResponse f n) ∧
      ∀ n : ℕ,TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (restoredCut s ∘ f))
        (iteratedDeriv n (restoredHS ∘ f)) atTop univ := by
  have derivatives (n : ℕ) (x : ℝ) : HasDerivAt (chargeResponse f n) (chargeResponse f (n+1) x) x := by
    apply hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (smooth_response_cutoffs hf (n+1)) _
      (fun y _ => (smooth_response_cutoffs hf n).tendsto_at (a:=y) (mem_univ _)) (mem_univ x)
    apply Filter.Eventually.of_forall
    intro s y _
    rw [iteratedDeriv_succ]
    exact (((((cut_regular s).restrict_scalars ℝ).comp hf).differentiable_iteratedDeriv n
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)) y).hasDerivAt
  have marks (n : ℕ) : iteratedDeriv n (restoredHS ∘ f)=chargeResponse f n := by
    induction n with
    | zero => funext x; simp [chargeResponse,sourceTaylor,Function.comp_def]
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun x => (derivatives n x).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv (fun n _ => ?_),marks,fun n => ?_⟩
  · rw [marks]; exact fun x => (derivatives n x).differentiableAt
  · rw [marks]; exact smooth_response_cutoffs hf n

end UV.WilsonCharge

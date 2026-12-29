import UV.CriticalWilsonCircle

/-! Skew symmetry and chirality of real hopping curves. Entrywise zero constraints persist along the complex Taylor curve. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]

structure Chiral (f:ℝ→TraceKernel I) : Prop where
  smooth : ContDiff ℝ ∞ f
  zero : ∀ x,(f x).1=0
  diag : ∀ x i,matrixEntry (f x).2 i i=0
  skew : ∀ x i j,matrixEntry (f x).2 i j = -conj (matrixEntry (f x).2 j i)

variable {f:ℝ→TraceKernel I}

theorem jet_apply {E G:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g:ℝ→E}
    (d:ContDiff ℝ ∞ g) (L:E→L[ℝ]G) (n:ℕ) :
    iteratedDeriv n (L ∘ g) = L ∘ iteratedDeriv n g:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact (L.hasFDerivAt.comp_hasDerivAt x ((d.differentiable_iteratedDeriv n
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)) x).hasDerivAt).deriv

theorem jet_vanish {E G:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g:ℝ→E}
    (d:ContDiff ℝ ∞ g) (L:E→L[ℝ]G) (z:∀ x,L (g x)=0) (n:ℕ) (x:ℝ) :
    L (iteratedDeriv n g x)=0:=by
  have h := congrFun (jet_apply d L n) x
  rw [show L ∘ g=(fun _=> (0:G)) from funext z] at h
  have a (m:ℕ):iteratedDeriv m (fun _:ℝ=> (0:G)) = (fun _=>0):=by
    induction m with
    | zero => simp
    | succ m ih=>rw [iteratedDeriv_succ,ih];funext _;simp
  rw [a] at h
  exact h.symm

omit [DecidableEq I] in
theorem Chiral.pair (h:Chiral f) (x y:ℝ) : ⟪(f x).2,(f y).2⟫.im=0:=by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm,lp.inner_eq_tsum,lp.inner_eq_tsum,
    ←(Equiv.prodComm I I).tsum_eq (fun p=>⟪(f y).2 p,(f x).2 p⟫)]
  apply tsum_congr
  rintro ⟨i,j⟩
  change ⟪matrixEntry (f y).2 j i,matrixEntry (f x).2 j i⟫ =
    ⟪matrixEntry (f x).2 i j,matrixEntry (f y).2 i j⟫
  rw [h.skew y j i,h.skew x j i,RCLike.inner_apply,RCLike.inner_apply,
    map_neg,starRingEnd_self_apply,neg_mul_neg,mul_comm]

omit [DecidableEq I] in
theorem Chiral.tangent (h:Chiral f) (x:ℝ) :
    ⟪(f x).2,(deriv f x).2⟫.im=0:=by
  let L:TraceKernel I→L[ℝ]ℝ:=Complex.imCLM.comp
    (((innerSL ℂ (f x).2).comp (ContinuousLinearMap.snd ℂ ℂ (HSKernel I))).restrictScalars ℝ)
  exact (by simpa only [iteratedDeriv_one] using jet_vanish h.smooth L (h.pair x) 1 x :
    L (deriv f x)=0)

omit [DecidableEq I] in
theorem Chiral.trace (h:Chiral f) (x:ℝ) (n:ℕ) (z:ℂ) :
    (sourceTaylor f x n z).1=0 ∧ ∀ i,matrixEntry (sourceTaylor f x n z).2 i i=0:=by
  have a (L:TraceKernel I→L[ℂ]ℂ) (v:∀ y,L (f y)=0) : L (sourceTaylor f x n z)=0:=by
    rw [sourceTaylor,map_sum]
    exact Finset.sum_eq_zero fun k _=>by
      rw [map_smul,show L (iteratedDeriv k f x)=0 from
        jet_vanish h.smooth (L.restrictScalars ℝ) v k x,smul_zero]
  exact ⟨a (ContinuousLinearMap.fst ℂ ℂ (HSKernel I)) h.zero,fun i=>
    a ((entryFunctional i i).comp (ContinuousLinearMap.snd ℂ ℂ (HSKernel I))) (fun y=>h.diag y i)⟩


end UV.CriticalWilson

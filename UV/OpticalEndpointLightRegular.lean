import UV.OpticalEndpointLightWeighted

/-! Removing the occupation truncation shows that eigenvectors are regular enough for both unbounded quadratures as form tests. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def Regular (x:M.D):Prop:=
   (Summable fun n:ℕ=>((n:ℝ)+1)*‖x.val n‖^2) ∧
   Summable fun n:ℕ=>((n:ℝ)+1)^2*‖M.base x n‖^2

theorem realize_weight (x:M.D) (S:Finset ℕ):∃ N:ℕ,∀ i∈S,
    ‖(M.cut N x).val i‖^2=((i:ℝ)+1)*‖x.val i‖^2 ∧
    ‖M.base (M.cut N x) i‖^2=((i:ℝ)+1)*‖M.base x i‖^2:=by
  refine ⟨S.sup (fun i=>i+1),fun i hi=>?_⟩
  have p:i+1≤S.sup (fun j=>j+1):=Finset.le_sup (f:=fun j=>j+1) hi
  rw [M.cut_base,M.cut_val]
  simp only [weight,min_eq_left p,amp_size,Nat.cast_add,Nat.cast_one,true_and]

variable {x:M.D} {E:ℝ}
theorem regular (w:M.Wave E x):M.Regular x:=by
  have p:=M.pos
  have a:Summable (fun i:ℕ=>(i:ℝ)*(((i:ℝ)+1)*‖M.base x i‖^2)):=by
    refine summable_of_sum_le (c:=M.price x E/M.k) (fun n=>by positivity) fun S=>?_
    obtain ⟨N,b⟩:=M.realize_weight x S
    rw [le_div_iff₀' p]
    have h:=((M.number (M.cut N x)).summable.sum_le_tsum S
      (fun _ _=>by positivity))
    rw [(M.number (M.cut N x)).tsum_eq] at h
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ h) p.le)
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (M.cut_bound w N))
    exact (Finset.sum_congr rfl fun (i:ℕ) hi=>congrArg ((i:ℝ)*·) (b i hi).2.symm).le
  have c:Summable (fun n:ℕ=>((n:ℝ)+1)*‖M.base x n‖^2):=by
    simpa only [add_mul,one_mul] using (M.occupation x).add (squares (M.base x)).summable
  refine ⟨summable_of_sum_le (c:=M.price x E) (fun _=>by positivity) fun S=>?_ ,
    (a.add c).congr fun i=>by ring⟩
  obtain ⟨N,b⟩:=M.realize_weight x S
  have h:=(squares (M.cut N x).val).summable.sum_le_tsum S (fun _ _=>sq_nonneg _)
  rw [(squares (M.cut N x).val).tsum_eq] at h
  exact (Finset.sum_congr rfl fun i hi=>(b i hi).1.symm).le.trans (h.trans
    ((le_add_of_nonneg_right (by positivity)).trans (M.cut_bound w N)))

end Mode

end UV.RadialLight

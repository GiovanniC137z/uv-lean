import UV.OpticalEndpointLightModes

/-! Summation by parts for the exact number basis and the canonical commutator. No boundary terms are dropped in the infinite sum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem adjoint_shift {x y u v:Ladder Z} (a:∀ i,u i=inc x i) (b:∀ i,v i=dec y i):
    ⟪u,y⟫=⟪x,v⟫:=by
  have h:=(hasSum_nat_add_iff' 1).mpr (lp.hasSum_inner (𝕜:=ℂ) u y)
  rw [Finset.range_one,Finset.sum_singleton,a,inc_zero,inner_zero_left,sub_zero] at h
  refine h.unique ((lp.hasSum_inner (𝕜:=ℂ) x v).congr_fun fun i=>?_)
  rw [b,a,inc,dec,Nat.add_sub_cancel,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem dec_inc (x:ℕ→Z) (i:ℕ):dec (inc x) i=inc (dec x) i+x i:=by
  have t (n:ℕ):(amp n:ℂ)*(amp n:ℂ)=(n:ℂ):=by
    rw [←sq,←Complex.ofReal_pow,amp_sq,Complex.ofReal_natCast]
  cases i with
  | zero =>
    rw [inc_zero,zero_add,dec,inc,smul_smul,t]
    simp
  | succ n =>
    rw [dec,inc,inc,dec,Nat.add_sub_cancel,Nat.add_sub_cancel,smul_smul,smul_smul,t,t]
    rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul]

theorem inc_map (A:Z→L[ℂ]Z) (f:ℕ→Z) (i:ℕ):
    inc (fun k=>A (f k)) i=A (inc f i):=(map_smul ..).symm
theorem dec_map (A:Z→L[ℂ]Z) (f:ℕ→Z) (i:ℕ):
    dec (fun k=>A (f k)) i=A (dec f i):=(map_smul ..).symm


end UV.RadialLight

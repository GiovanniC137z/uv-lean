import UV.CriticalWilsonTriangular

/-! The asymptotics of the normalized source follow by ordinary triangular division, without any inference of higher differentiability from a Peano expansion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open scoped Asymptotics
open Asymptotics
variable {A B:ℕ→ℂ} {f g:ℝ→ℂ}

theorem divide_expansion {N:ℕ} (a:ExpansionAt f A N) (d:B 0≠0)
    (b:∀ i≤N,ExpansionAt g B i) (p:∀ x,1≤‖g x‖):
    ExpansionAt (fun x=>f x/g x) (divideSeries A B) N:=by
  let D:=divideSeries A B
  let u (i:ℕ) (x:ℝ):=(x^i • D i)*(g x-poly B (N-i) x)
  have l (i:ℕ) (hi:i∈Finset.range (N+1)): u i =o[𝓝 0] (fun x:ℝ=>|x|^N):=by
    have c:(fun x:ℝ=>((x^i:ℝ):ℂ)) =O[𝓝 0] (fun x:ℝ=>|x|^i):=
      isBigO_of_le _ fun x=>by simp [norm_pow,Real.norm_eq_abs]
    have q:=b (N-i) (Nat.sub_le ..)
    unfold ExpansionAt at q
    have k:=c.mul_isLittleO (q.const_mul_left (D i))
    simp only [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at k
    apply k.congr_left
    intro x
    dsimp only [u]
    rw [Complex.real_smul,mul_assoc]
  have m:=IsLittleO.sum l
  unfold ExpansionAt at *
  have r:(fun x=>f x-poly D N x*g x) =o[𝓝 0] (fun x:ℝ=>|x|^N):=by
    apply (a.sub m).congr_left
    intro x
    rw [polynomial_division A d]
    simp only [u,D,poly,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
    ring
  apply IsBigO.trans_isLittleO _ r
  apply isBigO_of_le
  intro x
  have n:0<‖g x‖:=zero_lt_one.trans_le (p x)
  have w:g x≠0:=norm_pos_iff.mp n
  change ‖f x/g x-poly D N x‖ ≤ _
  rw [div_sub' w,mul_comm (g x),norm_div]
  exact div_le_self (norm_nonneg _) (p x)

namespace Chords
variable (M:Chords) {l:ℕ} (v w:Fin l→SpinSpace M.D.basis) (G:Ground)
variable {J:Sample→ℂ} (h:Insert J) (a:M.Admitted G)

def vjet:=M.jet (l:=0) Fin.elim0 Fin.elim0 G (fun _=>1)
def quotientJet (J:Sample→ℂ):=divideSeries (M.jet v w G J) (M.vjet G)

include a in
theorem zero_vjet :M.vjet G 0=M.vacuum G 0:=by
  have r:=(M.origin_absolute (l:=0) Fin.elim0 Fin.elim0 G (constant_insert 1) a 0).2.2
  rw [derivative_zero] at r
  simp only [vjet,jet,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,←r]
  rfl

theorem Allows.lower {B:Chords} {G:Ground} {n:ℕ} (l:B.Allows G n) (i:ℕ) (m:i≤n):
    B.Allows G i:=l.imp_right (fun q=>(Nat.cast_le.mpr m).trans_lt q)

include h a in
theorem normalized_expansion (N:ℕ) (p:M.Allows G N):
    ExpansionAt (M.normalized v w G J) (M.quotientJet v w G J) N:=
  divide_expansion (B:=M.vjet G) (M.expansion v w G h a N p)
    (by rw [M.zero_vjet G a];exact M.nonzero G a 0)
    (fun i l=>M.expansion (l:=0) Fin.elim0 Fin.elim0 G (constant_insert 1) a i (p.lower _ l))
    (M.denominator G a)

end Chords


end UV.CriticalWilson

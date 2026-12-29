import UV.HeatBulkResolvent

/-! Two test insertions on a radial propagator. The mixed estimate pairs the squared test cost at one end with the ordinary line cost at the other. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}
variable [Fintype I] {P K L U:Table I}


variable {Q:Table I} {A B C:ArrayField Ω I}
def insertPair (A B:ArrayField Ω I):ArrayField Ω I:=fun x t s=>
  (t.val:ℂ) • double (A x t s) (B x t s)

theorem pair (h:Stable μ c L A) (r:Stable μ c P B) (k:NN K) (q:NN Q)
    (s:∀ i j,L i j^2≤K i j*Q i j):
    Stable μ c ((16:ℝ) • (K*P*Q+Q*P*K)) (insertPair A B):=by
  have z:=(h.triple r h).contract (z:=fun t=>(t.val:ℂ))
    (fun t=>by rw [Complex.norm_real,Real.norm_of_nonneg t.property.1];exact t.property.2)
  exact z.grow (fun i j=>mul_le_mul_of_nonneg_left (double_bound k r.nn h.nn q s i j) (by norm_num:(0:ℝ)≤16))

def middle (A B C R S:ArrayField Ω I):ArrayField Ω I:=
  ((B-A)+(C-A))-(insertPair (B-A) R+insertPair (C-A) S)

theorem middle_bound {R S:ArrayField Ω I} (l:Stable μ c L (B-A)) (m:Stable μ c L (C-A))
    (u:Stable μ c Q ((B-A)+(C-A))) (r:Stable μ c P R) (t:Stable μ c P S)
    (k:NN K) (s:∀ i j,L i j^2≤K i j*Q i j):
    Stable μ c ((16:ℝ) • (Q+((K*P*Q+Q*P*K)+(K*P*Q+Q*P*K)))) (middle A B C R S):=by
  have a:=u.sub ((pair l r k u.nn s).add (pair m t k u.nn s))
  apply a.grow
  intro i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linarith only [u.nn i j]

theorem folded (P K Q:Table I):
    (16:ℝ) • (P*((16:ℝ) • (Q+((K*P*Q+Q*P*K)+(K*P*Q+Q*P*K))))*P)=
    (256:ℝ) • limitTable P K Q:=by
  rw [Matrix.mul_smul,smul_mul_assoc,smul_smul,show (16:ℝ)*16=256 by norm_num]
  simp only [limitTable,mul_add,add_mul,Matrix.mul_assoc,add_assoc]

end Fluctuation
end UV.HeatBulk

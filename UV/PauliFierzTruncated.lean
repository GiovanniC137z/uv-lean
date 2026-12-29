import UV.PauliFierzCoefficients
import UV.PauliFierzDuhamel

/-! Exact finite sums and their defects. A single vertex lowers the required truncation by one, and a contact lowers it by two. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable {t:ℝ} {f:Wave}

theorem tail_insert (n:ℕ) (p:0≤t) (h:Test f):
    (∑ k∈Finset.range n,e^(k+1)*B.insert x false (B.term x k) t f)=
      e^2*B.insert x false (B.series x e (n-1)) t f:=by
  rw [insert_series B x e _ _ p h]
  cases n with
  | zero=>simp
  | succ n=>
    rw [Finset.sum_range_succ',Nat.succ_sub_one]
    have b:B.insert x false (B.term x 0) t f=0:=by simp [insert,part,term]
    rw [b,mul_zero,add_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _=>by rw [coeff,pow_succ,pow_succ];ring

theorem series_rec (n:ℕ) (p:0≤t) (h:Test f):
    B.series x e (n+1) t f = B.bare t f+
      (e*B.insert x true (B.series x e n) t f+
       e^2*B.insert x false (B.series x e (n-1)) t f):=by
  rw [insert_series B x e true n p h,←B.tail_insert x e n p h]
  unfold series
  rw [Finset.sum_range_succ',pow_zero,one_mul,add_comm]
  have q (k):B.coeff x (k+1) t f=
      B.insert x true (B.coeff x k) t f+B.insert x false (B.term x k) t f:=by
    rw [coeff,term,coeff]
  simp_rw [q,mul_add]
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  have c:B.coeff x 0 t f=B.bare t f:=by rw [coeff,term]
  rw [c]
  congr 2
  exact Finset.sum_congr rfl fun k _=>by rw [pow_succ];ring

def err (n:ℕ) (u:ℝ) (z:Wave):=B.entry x e u z-B.series x e n u z

theorem diff_insert (n:ℕ) (b:Bool) (p:0≤t) (h:Test f):
    B.insert x b (B.err x e n) t f =
    B.insert x b (B.entry x e) t f - B.insert x b (B.series x e n) t f:=by
  unfold insert
  rw [←mul_sub,←integral_sub (B.exact_int x e b t h) (B.series_int x e b n p h)]
  rfl

theorem err_rec (n:ℕ) (p:0≤t) (h:Test f):
    B.err x e (n+1) t f=
    e*B.insert x true (B.err x e n) t f+
    e^2*B.insert x false (B.err x e (n-1)) t f:=by
  rw [err,duhamel _ _ _ h p,series_rec _ _ _ _ p h,diff_insert _ _ _ _ _ p h,
    diff_insert _ _ _ _ _ p h]
  ring

end Charge

end UV.PauliFierz

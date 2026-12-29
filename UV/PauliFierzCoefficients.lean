import UV.PauliFierzAccounts

/-! Ordered coefficients. Index zero is a zero placeholder. Index n+1 is the actual coefficient of eⁿ. The quadratic interaction uses the index two steps back. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def term : ℕ→Amplitude
  | 0=>fun _ _=>0
  | 1=>B.bare
  | n+2=>fun t f=>B.insert x true (term (n+1)) t f+B.insert x false (term n) t f

def coeff (n:ℕ) :=B.term x (n+1)
def series (n:ℕ) (t:ℝ) (f:Wave):=∑ k∈Finset.range n,e^k*B.coeff x k t f

theorem reg_term (n:ℕ):Regular (fun y=>B.term y n):=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    match n with
    | 0=>exact Regular.zero
    | 1=>exact Regular.bare B
    | k+2=>exact ((ih (k+1) (by omega)).insert B true).add ((ih k (by omega)).insert B false)

theorem reg_coeff (n:ℕ):Regular (fun y=>B.coeff y n):=B.reg_term _

theorem series_zero (t:ℝ) (f:Wave):B.series x e 0 t f=0:=by simp [series]

variable {t:ℝ} {f:Wave}

theorem series_int (b:Bool) (n:ℕ) (p:0≤t) (h:Test f):
    Integrable (B.part x b (B.series x e n) t f) unit:=by
  exact integrable_finset_sum (f:=fun k s=>e^k*B.part x b (B.coeff x k) t f s) (Finset.range n) fun k _=>
    ((B.reg_coeff k).part_int B b x h p).const_mul (e^k)

theorem insert_series (b:Bool) (n:ℕ) (p:0≤t) (h:Test f):
    B.insert x b (B.series x e n) t f=
      ∑ k∈Finset.range n,e^k*B.insert x b (B.coeff x k) t f:=by
  let G:=fun k s=>e^k*B.part x b (B.coeff x k) t f s
  change t*(∫ s,∑ k∈Finset.range n,G k s ∂unit)=_
  rw [integral_finset_sum (f:=G) _ (fun k _=>
    ((B.reg_coeff k).part_int B b x h p).const_mul (e^k)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold G
  rw [integral_const_mul,insert,mul_left_comm]

end Charge

end UV.PauliFierz

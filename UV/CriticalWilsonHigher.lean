import UV.CriticalWilsonCompression
import UV.CriticalWilsonBound

/-! Arbitrary real charge derivatives with the same compression gain as for the baseline matrix. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]
open Finset

theorem taylor_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ→E} {x : ℝ} (n : ℕ) {D : ℕ→ℝ} (bd : ∀ k,‖iteratedDeriv k f x‖≤D k)
    {B : ℝ} (hb : 1≤B) {z : ℂ} (hz : ‖z‖=(B*markScale D n)⁻¹) : B*‖f x-sourceTaylor f x n z‖≤1 := by
  let T := B*markScale D n
  have tp:0<B:=zero_lt_one.trans_le hb
  have ds (k : ℕ) : 0≤D k := (norm_nonneg _).trans (bd k)
  have dl : 1≤markScale D n := by unfold markScale; linarith only [sum_nonneg (s:=range n) (fun k _ => ds (k+1))]
  have bl:1≤T:=one_le_mul_of_one_le_of_one_le hb dl
  have bp : 0<T := zero_lt_one.trans_le bl
  have small : ‖z‖≤1 := hz.trans_le (inv_le_one_of_one_le₀ bl)
  have power (k : ℕ) : ‖z‖^(k+1)≤‖z‖ :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) small) (norm_nonneg z)).trans_eq (one_mul _)
  have scalar (k : ℕ) : ‖(((k+1).factorial:ℂ)⁻¹)*z^(k+1)‖≤T⁻¹ := by
    rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
    apply (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (k+1)))).trans
    exact (power k).trans_eq hz
  rw [sourceTaylor,sum_range_succ']
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,mul_one,one_smul,iteratedDeriv_zero]
  rw [add_comm, sub_add_cancel_left,norm_neg]
  have ts : (∑ i∈range n,‖(((((i+1).factorial:ℂ)⁻¹)*z^(i+1)) • iteratedDeriv (i+1) f x)‖)≤T⁻¹*(∑ i∈range n,D (i+1)) := by
    rw [mul_sum]
    exact sum_le_sum (fun k _ => by rw [norm_smul]; exact mul_le_mul (scalar k) (bd _) (norm_nonneg _) (inv_nonneg.mpr bp.le))
  have bs : T⁻¹*(∑ i∈range n,D (i+1))≤B⁻¹ := by
    rw [inv_mul_le_iff₀ bp,show T=B*markScale D n from rfl,
      mul_comm B, mul_assoc, mul_inv_cancel₀ tp.ne',mul_one]
    unfold markScale
    linarith
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (ts.trans bs)) tp.le).trans_eq
    (mul_inv_cancel₀ tp.ne')

variable {f:ℝ→TraceKernel I} {H B T:ℝ}

theorem Chiral.derivative (h:Chiral f) (x:ℝ) (n:ℕ) {D:ℕ→ℝ}
    (bd:∀ k,‖iteratedDeriv k f x‖≤D k)
    (len:‖(f x).2‖≤B) (sq:‖(f x).2‖^2≤H) (U:ℝ)
    (gain:∀ a:HSKernel I, ‖(f x).2-a‖≤1 → ‖a‖^2≤H+3 → U≤loss a):
    ‖iteratedDeriv n (restoredHS ∘ f) x‖ ≤ (n.factorial:ℝ)*((1+B)*markScale D n)^n*
      exp ((H+3-U)/2):=by
  have p:0≤B:=(norm_nonneg _).trans len
  have dp:0<markScale D n:=by
    unfold markScale
    linarith only [sum_nonneg (s:=range n) (fun k _ => (norm_nonneg _).trans (bd (k+1)))]
  apply circle_bound h.smooth x n (by positivity)
  intro z hz
  obtain ⟨ht,hd⟩:=h.trace x n z
  rw [restoredHS,ht,Complex.exp_zero,one_mul]
  apply (full_log _ hd).trans (exp_le_exp.mpr (div_le_div_of_nonneg_right _ (by norm_num)))
  let a:=(sourceTaylor f x n z).2
  have hb:1≤1+B:=by linarith
  have u:(1+B)*‖(f x).2-a‖≤1:=(mul_le_mul_of_nonneg_left (norm_snd_le
    (f x-sourceTaylor f x n z)) (by positivity:0≤1+B)).trans (taylor_small n bd hb hz)
  have v:‖(f x).2-a‖≤1:=(le_mul_of_one_le_left (norm_nonneg _) hb).trans u
  have w:=perturb len sq u
  exact sub_le_sub w (gain a v w)

theorem Chiral.high (h:Chiral f) (x:ℝ) (n:ℕ) {D:ℕ→ℝ}
    (bd:∀ k,‖iteratedDeriv k f x‖≤D k)
    (len:‖(f x).2‖≤B) (sq:‖(f x).2‖^2≤H)
    (s:Finset I) (ht:0<T) (hl:2*T+2≤low (f x).2 s):
    ‖iteratedDeriv n (restoredHS ∘ f) x‖ ≤ (n.factorial:ℝ)*((1+B)*markScale D n)^n*
      exp ((H+3-T^2/(2*((s.card:ℝ)+(H+3))))/2):=by
  exact h.derivative x n bd len sq _ fun a v w=>stable_compress _ a s ht hl v w


end UV.CriticalWilson

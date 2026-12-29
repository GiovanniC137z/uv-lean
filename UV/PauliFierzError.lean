import UV.PauliFierzTruncated

/-! A uniform strong-test remainder bound for every Taylor truncation at zero. The exact contraction is leftmost. The cost is uniform on the closed simplex, independently of the squared width. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {x:Ω→Slot} {F G:Ω→Wave}

namespace Charge
variable (B:Charge)

def Defect (n:ℕ):Prop:=
  ∀ ⦃S:Type⦄ [MeasurableSpace S] {y:S→Slot} {U:S→Wave} {s:S→ℝ} {T:ℝ},
    Family y U→Measurable s→0≤T→(∀ i,s i∈Icc 0 T)→
    ∃ C:Slot→ℝ,Paid C ∧ ∀ e:ℝ, |e|≤1→∀ i,|B.err (y i) e n (s i) (U i)|≤C (y i)*|e|^n

theorem insert_bound {n:ℕ} (g:B.Defect n) (b:Bool) {t:Ω→ℝ} {T:ℝ}
    (h:Family x F) (m:Measurable t) (k:0≤T) (r:∀ i,t i∈Icc 0 T):
    ∃ C:Slot→ℝ,Paid C ∧ ∀ e:ℝ,|e|≤1→∀ i,
      |B.insert (x i) b (B.err (x i) e n) (t i) (F i)|≤C (x i)*|e|^n:=by
  obtain ⟨C,p,w⟩:=g (h.step B b m) (left_m (m.comp measurable_fst) measurable_snd)
    k (fun z=>left_range (r z.1) z.2)
  refine ⟨_,(Paid.fixed k).mul p,fun e j i=>?_⟩
  rw [insert,abs_mul,abs_of_nonneg (r i).1,mul_assoc]
  exact mul_le_mul (r i).2 (abs_integral (fun s=>w e j (i,s))) (abs_nonneg _) k

theorem defect (n:ℕ):B.Defect n:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro S _ y U s T h m k t
    cases n with
    | zero=>
      obtain ⟨C,p,b⟩:=h.entry_bound B
      refine ⟨C,p,fun e _ i=>?_⟩
      rw [err,series_zero,sub_zero,pow_zero,mul_one]
      exact b _ _ _
    | succ n=>
      obtain ⟨C,p,b⟩:=B.insert_bound (ih n (by omega)) true h m k t
      obtain ⟨D,l,z⟩:=B.insert_bound (ih (n-1) (by omega)) false h m k t
      refine ⟨_,p.add l,fun e j i=>?_⟩
      rw [err_rec B _ e n (t i).1 (h.test i),add_mul]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_pow]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left (b e j i) (abs_nonneg e)).trans_eq
          (by rw [pow_succ];ring)
      refine (mul_le_mul_of_nonneg_left (z e j i) (sq_nonneg _)).trans ?_
      rw [mul_left_comm,←pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg e) j (by omega)) (l.nn _)
end Charge

end UV.PauliFierz

import UV.PauliFierzCostRules
import UV.PauliFierzSeparable

/-! Test families allow arbitrary extra measurable parameters. A single exponential cost controls every point of the parameter space at each depth. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {x:Ω→Slot} {F G:Ω→Wave}

structure Family (x:Ω→Slot) (F:Ω→Wave) : Prop where
  slot:Measurable x
  test:∀ i,Test (F i)
  joint:Measurable (Function.uncurry F)
  bd:∃ N:ℕ,∃ a:ℝ,∃ C:Slot→ℝ,0<a ∧ Paid C ∧
    ∀ i,Major N (a*(x i).1) (C (x i)) (F i)

namespace Family

theorem pull {Ω':Type} [MeasurableSpace Ω'] (h:Family x F) {r:Ω'→Ω} (m:Measurable r):
    Family (fun i=>x (r i)) (fun i=>F (r i)):=by
  obtain ⟨N,a,C,p,k,b⟩:=h.bd
  exact ⟨h.slot.comp m,fun i=>h.test _,h.joint.comp
    ((m.comp measurable_fst).prodMk measurable_snd),N,a,C,p,k,fun _=>b _⟩

theorem vac (h:Measurable x):Family x (fun _=>PauliFierz.vac):=
  ⟨h,fun _=>vacuum,vacuum.1.comp measurable_snd,0,1,fun _=>1,zero_lt_one,
    .fixed zero_le_one,fun _=>vac_major ..⟩

theorem plus (h:Family x F) (g:Family x G):Family x (fun i=>F i+G i):=by
  obtain ⟨N,a,C,p,k,b⟩:=h.bd
  obtain ⟨L,d,U,l,r,v⟩:=g.bd
  refine ⟨h.slot,fun i=>(h.test i).add (g.test i),h.joint.add g.joint,max N L,min a d,_,
    lt_min p l,k.add r,fun i=>?_⟩
  have t:0≤(x i).1.val:=(x i).1.property.le
  exact ((b i).enlarge (le_max_left ..) (mul_le_mul_of_nonneg_right (min_le_left ..) t) le_rfl).add
    ((v i).enlarge (le_max_right ..) (mul_le_mul_of_nonneg_right (min_le_right ..) t) le_rfl)

theorem times (h:Family x F) {c:Ω→ℂ} (m:Measurable c) {U:Slot→ℝ} (k:Paid U)
    (l:∀ i,‖c i‖≤U (x i)):Family x (fun i=>c i • F i):=by
  obtain ⟨N,a,C,p,u,b⟩:=h.bd
  exact ⟨h.slot,fun i=>(h.test i).smul _,(m.comp measurable_fst).mul h.joint,
    N,a,_,p,k.mul u,fun i=>((b i).smul _).enlarge le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (l i) (u.nn _))⟩

theorem const_smul (h:Family x F) (c:ℂ):Family x (fun i=>c • F i):=
  h.times measurable_const (.fixed (norm_nonneg c)) (fun _=>le_rfl)

theorem minus (h:Family x F) (g:Family x G):Family x (fun i=>F i-G i):=by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.plus (g.const_smul (-1))

theorem sum {Y:Fin 3→Ω→Wave} (h:∀ i,Family x (Y i)):
    Family x (fun z=>∑ i,Y i z):=by
  simp_rw [Fin.sum_univ_three]
  exact ((h 0).plus (h 1)).plus (h 2)

theorem norm_bound (h:Family x F):∃ C:Slot→ℝ,Paid C ∧ ∀ i,‖(h.test i).ket‖≤C (x i):=by
  obtain ⟨N,a,C,p,k,b⟩:=h.bd
  refine ⟨_,Paid.add (Paid.fixed zero_le_one) ((k.pow 2).mul (Paid.sectors p N)),fun i=>?_⟩
  have l:= (b i).cost (mul_pos p (x i).1.property) (h.test i)
  change ‖vec (F i)‖≤_
  nlinarith [sq_nonneg (‖vec (F i)‖-1)]

end Family

end UV.PauliFierz

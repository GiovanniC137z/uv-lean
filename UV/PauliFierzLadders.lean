import UV.PauliFierzFamily
import UV.PauliFierzParameters
import UV.PauliFierzMarks

/-! Each photon has its own form factor. Creation retains the finite-slot combinatorial factor, and annihilation pays the exact radial integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {x:Ω→Slot} {F G:Ω→Wave}

open Charge
theorem g_joint (B:Charge) (m:Measurable x) (j:Fin 3):
    Measurable (fun p:Ω × Mode=>B.g (x p.1) j p.2):=by
  have a:Measurable (fun p:Ω × Mode=>filterF (x p.1).1 (x p.1).2 (freq p.2)):=by
    exact (((m.snd.subtype_coe.comp measurable_fst).neg.mul
      ((freq_m.comp measurable_snd).pow_const (2:ℕ))).sub
        ((m.fst.subtype_coe.comp measurable_fst).mul (freq_m.comp measurable_snd))).exp
  exact a.mul (((PiLp.continuous_apply 2 _ j).measurable.comp B.d.eps_m).comp measurable_snd)

namespace Family

theorem down (h:Family x F) (B:Charge) (j:Fin 3):
    Family x (fun i=>ann (B.g (x i) j) (F i)):=by
  obtain ⟨N,a,C,p,k,b⟩:=h.bd
  refine ⟨h.slot,fun i=>(h.test i).ann (B.smear _ _),?_,N,a,_,p,
    ((Paid.fixed zero_le_one).mul k).mul (Paid.one_rate p),
    fun i=>(b i).ann (B.g_bd (x i) j) zero_le_one (mul_pos p (x i).1.property)⟩
  have m:Measurable (fun q:(Ω × Config) × Mode=>
      (B.g (x q.1.1) j q.2:ℂ)*F q.1.1 (q.2::q.1.2)):=
    ((g_joint B h.slot j).comp (measurable_fst.fst.prodMk measurable_snd)).complex_ofReal.mul
      (h.joint.comp (measurable_fst.fst.prodMk (cons_m measurable_snd measurable_fst.snd)))
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem up (h:Family x F) (B:Charge) (j:Fin 3):
    Family x (fun i=>create (B.g (x i) j) (F i)):=by
  obtain ⟨N,a,C,p,k,b⟩:=h.bd
  refine ⟨h.slot,fun i=>(h.test i).create (B.smear _ _),?_,N+1,min a 1,_,lt_min p zero_lt_one,
    (Paid.fixed (by positivity:0≤(N+1:ℝ))).mul ((Paid.fixed zero_le_one).mul k),fun i=>?_⟩
  · exact pick_joint (F:=fun p:Ω × Place=>(B.g (x p.1) j p.2.1:ℂ)*F p.1 p.2.2)
      (((g_joint B h.slot j).comp (measurable_fst.prodMk measurable_snd.fst)).complex_ofReal.mul
        (h.joint.comp (measurable_fst.prodMk measurable_snd.snd)))
  have a':0≤(x i).1.val:=(x i).1.property.le
  apply ((b i).enlarge le_rfl (mul_le_mul_of_nonneg_right (min_le_left ..) a') le_rfl).create
    zero_le_one
  exact B.g_exp _ _ (mul_le_of_le_one_left a' (min_le_right ..))

theorem pot (h:Family x F) (B:Charge) (j:Fin 3):
    Family x (fun i=>B.potentialF (x i) j (F i)):=
  (h.down B j).plus (h.up B j)

end Family

end UV.PauliFierz

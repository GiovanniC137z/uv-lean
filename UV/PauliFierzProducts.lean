import UV.PauliFierzLadders
import UV.PauliFierzEntry

/-! Stability of the common absolute bounds and joint measurability under free propagation, recoil and both interaction vertices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {x:Ω→Slot} {F G:Ω→Wave}

namespace Family

theorem momentum (h:Family x F) (j:Fin 3):Family x (fun i=>diag (K j) (F i)):=by
  obtain ⟨N,a,C,p,k,b⟩:=h.bd
  refine ⟨h.slot,fun i=>(h.test i).diag (k_symbol j),
    ((K_m j).comp measurable_snd).complex_ofReal.mul h.joint,
    N,a/2,_,half_pos p,((Paid.fixed zero_le_one).add (Paid.inv_half p)).mul k,fun i=>?_⟩
  rw [div_mul_eq_mul_div]
  exact (b i).diag (mul_pos p (x i).1.property) (k_symbol j)

theorem drift (h:Family x F) (B:Charge) (j:Fin 3):
    Family x (fun i=>B.dmark j (F i)):=by
  simp_rw [B.dmark_eq]
  exact (h.const_smul _).minus (h.momentum _)

theorem free (h:Family x F) (B:Charge) {t:Ω→ℝ} (m:Measurable t):
    Family x (fun i=>B.free (t i) (F i)):=by
  obtain ⟨N,a,C,p,k,b⟩:=h.bd
  exact ⟨h.slot,fun i=>B.free_test _ (h.test i),
    (((m.comp measurable_fst).max measurable_const).neg.mul (B.energy_m.comp measurable_snd)).exp.complex_ofReal.mul h.joint,N,a,C,p,k,fun i=>B.free_major _ (b i)⟩

theorem single (h:Family x F) (B:Charge):
    Family x (fun i=>B.single (x i) (F i)):=by
  have a j:Family x (fun i=>B.cross (x i) j (F i)):=
    ((h.pot B j).drift B j).plus ((h.drift B j).pot B j)
  exact (sum a).const_smul _

theorem contact (h:Family x F) (B:Charge):
    Family x (fun i=>B.contact (x i) (F i)):=by
  have a j:Family x (fun i=>B.twice (x i) j (F i)):=(h.pot B j).pot B j
  refine (h.times (Charge.cost_cont.measurable.comp h.slot).complex_ofReal.neg
    Paid.cost_paid ?_).minus ((sum a).const_smul _)
  intro i
  rw [norm_neg,Complex.norm_real,Function.comp_apply,Real.norm_of_nonneg (vacuumCost_nn ..)]
  exact Paid.cost_bound _

theorem lift_sm (h:Family x F): StronglyMeasurable (fun i=>lift (F i)):=by
  simp_rw [(h.test _).lift_eq]
  exact strong_ket h.test h.joint

theorem entry (h:Family x F) (B:Charge) (e:ℝ) {t:Ω→ℝ} (m:Measurable t):
    Measurable (fun i=>B.entry (x i) e (t i) (F i)) :=
  Complex.continuous_re.measurable.comp (((B.column_sm e (embed v)).comp_measurable
    (m.prodMk h.slot)).inner (𝕜:=ℂ) h.lift_sm).measurable

theorem bare (h:Family x F) (B:Charge) {t:Ω→ℝ} (m:Measurable t):
    Measurable (fun i=>B.bare (t i) (F i)):=
  Complex.continuous_re.measurable.comp ((stronglyMeasurable_const (b:=embed v)).inner
    (𝕜:=ℂ) (h.free B m).lift_sm).measurable
end Family

end UV.PauliFierz

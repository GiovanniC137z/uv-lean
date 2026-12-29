import UV.PauliFierzMeasurable
import UV.PauliFierzSupport

/-! Integration against the conserved boundary label gives the mixed Laplace law. Its support cannot collapse to one energy even if the means vary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable (L:Law)

def mixed : Measure ℝ := L.ν.bind (fun r=>B.ρ (L.slot r) e)
def average (t:ℝ) := ∫ r,B.transfer (L.slot r) e t ∂L.ν

theorem slot_prob : Measurable (fun r=>B.ρ (L.slot r) e) :=
  (B.rho_measurable e).comp L.slot_m

instance mixed_prob : IsProbabilityMeasure (B.mixed e L):=by
  constructor
  rw [mixed,Measure.bind_apply MeasurableSet.univ (B.slot_prob e L).aemeasurable]
  simp

theorem mixed_above : ∀ᵐ E ∂B.mixed e L,B.M≤E:=by
  rw [ae_iff,mixed,Measure.bind_apply (show MeasurableSet {q:ℝ|¬B.M≤q} from
    (measurableSet_Ici (a:=B.M)).compl)
    (B.slot_prob e L).aemeasurable]
  rw [lintegral_congr_ae (g:=fun _=>0) (.of_forall fun r=>ae_iff.mp (B.rho_above (L.slot r) e))]
  simp

theorem mixed_spread (p:e≠0) : Spread (B.mixed e L):=
  Spread.mix L.ν (B.slot_prob e L) fun _=>B.rho_spread _ p

theorem transfer_nn {t:ℝ} (h:0≤t) : 0≤B.transfer x e t:=by
  rw [←(B.rho_heat x e h).2]
  exact integral_nonneg fun _=>(exp_pos _).le

theorem mixed_laplace {t:ℝ} (h:0≤t):
    (∫ q,exp (-t*q) ∂B.mixed e L)=B.average e L t:=by
  have q (r:Depth):ENNReal.ofReal (B.transfer (L.slot r) e t)=
      ∫⁻ z,ENNReal.ofReal (exp (-t*z)) ∂B.ρ (L.slot r) e:=by
    rw [←(B.rho_heat _ _ h).2]
    exact ofReal_integral_eq_lintegral_ofReal (B.rho_heat _ _ h).1 (.of_forall fun _=>(exp_pos _).le)
  have m:Measurable (fun z:ℝ=>exp (-t*z)):=by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _=>(exp_pos _).le) m.aestronglyMeasurable,
    average,integral_eq_lintegral_of_nonneg_ae (.of_forall fun _=>B.transfer_nn _ e h)
      (((B.transfer_m e t).comp L.slot_m).aestronglyMeasurable),
    mixed,Measure.lintegral_bind (B.slot_prob e L).aemeasurable m.ennreal_ofReal.aemeasurable]
  simp_rw [q]

end Charge

end UV.PauliFierz

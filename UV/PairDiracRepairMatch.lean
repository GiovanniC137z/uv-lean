import UV.PairDiracRepairWick

/-! All independent photon variables in the same product measure. Spatial balance and finite polarization contractions can be imposed as bounded measurable multipliers without losing a frequency variable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {J : Type} [Fintype J]
abbrev Momenta (J : Type) := J → Photon
abbrev photons (J : Type) [Fintype J] : Measure (Momenta J) :=
  Measure.pi (fun _ : J => photonLaw)

variable (M : Model) (a : ℝ) (L : J → Line)

def wickValue (q : Momenta J) := ∏ j,(L j).value M (q j)
def wickPay (q : Momenta J) := ∏ j,(L j).pay M a (q j)

theorem wick_meas : Measurable (wickValue M L) :=
  Finset.measurable_fun_prod _ fun i _ => ((L i).value_meas M).comp (measurable_pi_apply _)

theorem wick_nonneg (q : Momenta J) : 0≤wickPay M a L q :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (face_nonneg _ _ _ _ _) (face_nonneg _ _ _ _ _)

theorem wick_finite {a : ℝ} (ha : 0<a) :
    Integrable (fun q => ‖wickValue M L q‖ * wickPay M a L q) (photons J) := by
  simp only [wickValue,wickPay,norm_prod,←Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i => (L i).finite M ha)

end UV.FixedShell

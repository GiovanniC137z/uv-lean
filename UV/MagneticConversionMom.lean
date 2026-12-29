import UV.MagneticConversionShell

/-! Momentum probabilities, including unnormalised vectors, and their characteristic functions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
namespace Free
variable (F:Free μ)

def weight (v:X) := fun x=>ENNReal.ofReal (‖v x‖^2)
theorem weight_m (v:X):AEMeasurable (weight v) μ:=
  ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2).ennreal_ofReal
theorem density_finite (v:X) : IsFiniteMeasure (μ.withDensity (weight v)):=by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp
    (Lp.memLp v)).lintegral_lt_top

def momentum (v:X):Measure S:=Measure.map F.P (μ.withDensity (weight v))

instance mom_fin (v:X):IsFiniteMeasure (F.momentum v):=by
  letI:=density_finite v
  unfold momentum;infer_instance

theorem char (v:X) (c:S) :charFun (F.momentum v) c=⟪v,F.U c v⟫:=by
  change (∫ p,phase (inner ℝ p c) ∂Measure.map F.P (μ.withDensity (weight v)))=_
  rw [integral_map F.Pm.aemeasurable (by unfold phase;fun_prop : AEStronglyMeasurable
      (fun p:S=>phase (inner ℝ p c)) (F.momentum v)),
    integral_withDensity_eq_integral_toReal_smul₀ (weight_m v)
      (.of_forall fun _=>ENNReal.ofReal_lt_top) _,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.U_ae c v] with x e
  rw [e,RCLike.inner_apply,weight,ENNReal.toReal_ofReal (sq_nonneg _),←Complex.coe_smul,
    smul_eq_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring

theorem char_plus (ρ σ:Measure S) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (c:S):
    charFun (ρ+σ) c=charFun ρ c+charFun σ c:=by
  have a (ν:Measure S) [IsFiniteMeasure ν]:Integrable (fun x:S=>phase (inner ℝ x c)) ν:=by
    refine (integrable_const (μ:=ν) (1:ℝ)).mono' ?_ (.of_forall fun _=>by simp)
    unfold phase;fun_prop
  exact integral_add_measure (a ρ) (a σ)

end Free
end UV.Conversion

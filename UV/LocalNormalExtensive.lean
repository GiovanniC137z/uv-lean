import UV.LocalNormalSurface

/-! The connected term integrated over all allowed translates, divided by the full volume, converges to the rooted integral. The conclusion uses no assumption of convergence of an interacting pressure. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)
open scoped Pointwise
variable {D:Set S}

variable {T:Type} [MeasurableSpace T] (μ:Measure T)

def box (D:Set S) (f:(T × Rel)→ℂ):ℂ:=
  ∫ z,(∫ c in D,testRoot D z.2 c • f z) ∂μ.prod volume

def Extends (f:(T × Rel)→ℂ):Prop:=
  Integrable f (μ.prod volume) ∧ ∀ D:Set S,IsOpen D→Bornology.IsBounded D→D.Nonempty→
    Tendsto (fun R:ℝ=>(volume.real (R • D))⁻¹ • box μ (R • D) f) atTop
      (𝓝 (∫ z,f z ∂μ.prod volume))

theorem per_volume (D:Set S) (f:(T × Rel)→ℂ):
    (volume.real D)⁻¹ • box μ D f=∫ z,fraction D z.2 • f z ∂μ.prod volume:=by
  unfold box
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_smul_const,fraction,mul_smul]

theorem extensive {f:(T × Rel)→ℂ} (h:Integrable f (μ.prod volume)):Extends μ f:=by
  refine ⟨h,fun D o b u=>?_⟩
  simp_rw [per_volume]
  apply tendsto_integral_filter_of_dominated_convergence (fun z=>‖f z‖)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R p
    have a:Measurable (fun z:T × Rel=>fraction (R • D) z.2):=
      (fraction_m (o.smul₀ p.ne')).comp measurable_snd
    exact a.aestronglyMeasurable.smul h.1
  · filter_upwards with R
    filter_upwards with z
    rw [norm_smul,Real.norm_of_nonneg (fraction_pos ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (fraction_le (b.smul₀ _) _)
  · exact h.norm
  filter_upwards with z
  simpa using (fraction_limit o b u z.2).smul (tendsto_const_nhds (x:=f z))


end UV.LocalNormal

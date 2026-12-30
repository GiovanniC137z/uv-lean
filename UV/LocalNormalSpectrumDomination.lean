import UV.LocalNormalSpectrumMoment
import UV.LocalNormalSublinear

/-! Pointwise sublinearity controls the actual integrated depth cost. The bound holds on almost every spatial slice and uses its full squared norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable {H : Packet h} {m : 0 < M} {b : HilbertBasis I ℝ G}
namespace Wave
variable (A : Wave H m b) (D : Region)

def Q (P : Depth) (u : I → ℝ) := ∫ x, qcost P (A.X (x,u)) ∂D.μ

theorem Q_meas (P : Depth) : Measurable (A.Q D P) :=
  (((qcost_m P).comp A.meas).stronglyMeasurable.integral_prod_left' (μ:=D.μ)).measurable

theorem Q_nonneg (P : Depth) (u : I → ℝ) : 0 ≤ A.Q D P u :=
  integral_nonneg fun _ => zero_le_one.trans (qcost_unit P _)

theorem Q_bound (P : Depth) {ε C : ℝ} (r : ∀ z, qcost P z ≤ ε*z^2+C) :
    ∀ᵐ u ∂white I, Integrable (fun x => qcost P (A.X (x,u))) D.μ ∧
      A.Q D P u ≤ ε*A.square D u + C*D.V := by
  filter_upwards [A.spatial D] with u hu
  have i := hu.integrable_norm_pow (p:=2) (by decide)
  simp only [Real.norm_eq_abs,sq_abs] at i
  have k := (i.const_mul ε).add (integrable_const C)
  have g : Integrable (fun x => qcost P (A.X (x,u))) D.μ := by
    refine k.mono' ((qcost_m P).comp
      (A.meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (zero_le_one.trans (qcost_unit P _))]
    exact r _
  refine ⟨g, (integral_mono g k (fun _ => r _)).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul ε) (integrable_const C),integral_const_mul,
    integral_const,smul_eq_mul,D.mass,mul_comm D.V]
  rfl

theorem Q_ae (P : Depth) (d : P.δ < 3/5) :
    ∀ᵐ u ∂white I, Integrable (fun x => qcost P (A.X (x,u))) D.μ := by
  obtain ⟨_,_,r⟩ := sublinear P d zero_lt_one
  exact (A.Q_bound D P r).mono fun _ e => e.1

end Wave

end UV.LocalNormal.Spectrum

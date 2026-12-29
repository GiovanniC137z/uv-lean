import UV.MagneticConversionClusterWick
import UV.MagneticConversionClusterTranslation

/-! Finite sums over spin and polarization assignments, component partitions, field pairings, source contacts and time orderings. Absolute convergence holds term by term. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

namespace Wick
variable {P:Depth} {R:Polarization} {n l:ℕ} (H:Wick P R n l)
abbrev Relative:=(H.D.layout P R).Centers

def raw (F:Field) (z:Variables n l × H.Relative):ℂ:=
  H.transfer z.1*(H.D.layout P R).all P F H.A H.shift (H.D.clocks P R) z

theorem raw_i (F:Field) (T:ℝ):
    Integrable (H.raw F) (((times T n).prod volume).prod volume):=by
  have u:=(H.D.layout P R).joint P F (μ:=volume) (ν:=times T n) H.A H.independent
    H.shift _ (H.D.clocks_m P R)
  exact u.bdd_mul (H.transfer_m.comp measurable_fst).aestronglyMeasurable
    ⟨_,fun z=>H.transfer_le z.1⟩

theorem order_eq (F:Field) (y:Variables n l):
    (∫ x,H.raw F (y,x))=H.tested F y:=by
  unfold raw tested Layout.all Layout.coefficient
  dsimp only
  rw [integral_const_mul,Layout.fourier]

def finite (H:ι→Wick P R n l) (F:Field) (y:Variables n l):ℂ:=∑ i,(H i).tested F y

omit [DecidableEq ι] in
theorem order_i (H:ι→Wick P R n l) (F:Field) (T:ℝ):
    Integrable (finite H F) ((times T n).prod volume):=
  integrable_finset_sum _ fun i _=>(H i).tested_i F T

theorem fubini (F:Field) (T:ℝ):
    (∫ z,H.raw F z ∂((times T n).prod volume).prod volume)=
      ∫ y,H.tested F y ∂(times T n).prod volume:=by
  letI h:SFinite (times T n):=inferInstance
  letI j:SFinite (volume:Measure (Fin l→S)):=inferInstance
  letI:SFinite ((times T n).prod (volume:Measure (Fin l→S))):=Measure.prod.instSFinite
  rw [integral_prod _ (H.raw_i F T)]
  simp_rw [H.order_eq]

end Wick

def Orders (P:Depth) (R:Polarization):Prop:=
  ∀ (F:Field) (T:ℝ) (n l:ℕ),
    (∀ H:Wick P R n l,Integrable (H.raw F) (((times T n).prod volume).prod volume) ∧
      Integrable (H.tested F) ((times T n).prod volume) ∧
      (∫ z,H.raw F z ∂((times T n).prod volume).prod volume)=
        ∫ y,H.tested F y ∂(times T n).prod volume) ∧
    ∀ (m:ℕ) (H:Fin m→Wick P R n l),Integrable (Wick.finite H F) ((times T n).prod volume)

theorem orders (P:Depth) (R:Polarization):Orders P R:=fun F T _ _=>
  ⟨fun H=>⟨H.raw_i F T,H.tested_i F T,H.fubini F T⟩,fun _ H=>Wick.order_i H F T⟩


end Cluster
end UV.Conversion

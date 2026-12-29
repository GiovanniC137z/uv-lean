import UV.MagneticConversionClusterSlab
import UV.MagneticConversionClusterContacts

/-! One fixed spin, polarization and contraction assignment after routing. A line uses the spatial momentum of its incidence. Equal-time contacts and both source insertions are allowed. -/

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

structure Line (n:ℕ) (J:Type) where
  earlier:Fin n
  later:Fin n
  slot:J
  mass:ℝ
  equality:Bool

structure Wick (P:Depth) (R:Polarization) (n l:ℕ) where
  blocks:ℕ
  D:Blocks blocks n
  A:(Fin l→S)→ₗ[ℝ]((D.layout P R).Inc→S)
  independent:Function.Injective A
  shift:(D.layout P R).Inc→S
  count:ℕ
  edge:Fin count→Line n (D.layout P R).Inc
  constant:ℂ

namespace Wick
variable {P:Depth} {R:Polarization} {n l:ℕ} (H:Wick P R n l)

abbrev Variables (n l:ℕ):=(Fin n→ℝ) × (Fin l→S)

def line (s:Line n (H.D.layout P R).Inc) (y:Variables n l):ℂ:=
  forward s.equality s.mass (y.1 s.earlier) (y.1 s.later) (H.A y.2 s.slot+H.shift s.slot)

theorem line_m (s:Line n (H.D.layout P R).Inc):Measurable (H.line s):=by
  have h:Measurable (fun y:Variables n l=>H.A y.2 s.slot+H.shift s.slot):=
    (((measurable_pi_iff.mp H.A.continuous_of_finiteDimensional.measurable) s.slot).comp
      measurable_snd).add measurable_const
  exact forward_m _ _ ((measurable_pi_apply _).comp measurable_fst)
    ((measurable_pi_apply _).comp measurable_fst) h

def transfer (y:Variables n l):ℂ:=H.constant*∏ i:Fin H.count,H.line (H.edge i) y

theorem transfer_m:Measurable H.transfer:=
  measurable_const.mul (Finset.measurable_fun_prod (f:=fun i=>H.line (H.edge i))
    Finset.univ (fun i _=>H.line_m (H.edge i)))

theorem transfer_le (y:Variables n l):‖H.transfer y‖≤‖H.constant‖:=by
  rw [transfer,norm_mul,norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _=>norm_nonneg _) (fun _ _=>forward_le _ _ _ _ _))

def tested (F:Field) (y:Variables n l):ℂ:=
  H.transfer y*(H.D.layout P R).coefficient P F H.A H.shift (H.D.clocks P R) y

theorem tested_i (F:Field) (T:ℝ):Integrable (H.tested F) ((times T n).prod volume):=
  ((H.D.layout P R).absolute P F H.A H.independent H.shift _ (H.D.clocks_m P R)).bdd_mul
    H.transfer_m.aestronglyMeasurable ⟨_,H.transfer_le⟩
end Wick


end Cluster
end UV.Conversion

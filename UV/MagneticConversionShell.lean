import UV.MovingGaussHilbert
import UV.ContinuationSectorPlane
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Free relativistic Fock coordinates. The coordinate includes all species, polarizations and spectral multiplicities. No limit on the length of an occupied list. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ

def dispersion (p:S×ℝ) := √(‖p.1‖^2+p.2^2)

theorem many_body (l:List (S×ℝ)):
    ‖(l.map Prod.fst).sum‖ ≤ (l.map dispersion).sum:=by
  induction l with
  | nil=>simp
  | cons p l ih=>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine (norm_add_le ..).trans (add_le_add ?_ ih)
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg p.2])

structure Free (μ:Measure Ω) where
  P : Ω→S
  E : Ω→ℝ
  Pm : Measurable P
  Em : Measurable E
  particles : ∀ x,∃ l:List (S×ℝ),P x=(l.map Prod.fst).sum ∧ E x=(l.map dispersion).sum

namespace Free
variable (F:Free μ)

theorem floor (x:Ω): ‖F.P x‖≤F.E x:=by
  obtain ⟨l,h,e⟩:=F.particles x
  rw [h,e]; exact many_body l

theorem nonneg (x:Ω):0≤F.E x:=(norm_nonneg _).trans (F.floor x)

def U (c:S): X ≃ₗᵢ[ℂ] X:=phaseUnitary (show Measurable (fun x=>inner ℝ (F.P x) c) from (show Continuous (fun p:S=>inner ℝ p c) by fun_prop).measurable.comp F.Pm)

theorem U_ae (c:S) (v:X):
    ⇑(F.U c v)=ᵐ[μ] fun x=>phase (inner ℝ (F.P x) c)*v x:=phaseUnitary_ae _ _

theorem U_zero (v:X): F.U 0 v=v:=by
  apply Lp.ext;filter_upwards [F.U_ae 0 v] with x h; simp [h]

theorem U_add (c d:S) (v:X): F.U (c+d) v=F.U c (F.U d v):=by
  apply Lp.ext
  filter_upwards [F.U_ae (c+d) v,F.U_ae c (F.U d v),F.U_ae d v] with x h g k
  rw [h,g,k,inner_add_right,phase_add,mul_assoc]

theorem U_move (c:S) (v w:X):⟪F.U c v,w⟫=⟪v,F.U (-c) w⟫:=by
  rw [←(F.U c).inner_map_map v (F.U (-c) w),←F.U_add,add_neg_cancel,F.U_zero]

end Free
end UV.Conversion

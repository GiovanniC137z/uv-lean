import UV.MagneticConversionSum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Translation of the center in the co-moving output representation, on the spatial Hilbert space of all three components. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
local notation "Z" => Lp X 2 (volume:Measure S)
local notation "A3" => PiLp 2 (fun _:Fin 3=>Z)
variable {F:Free μ}

abbrev Triple (μ:Measure Ω):=PiLp 2 (fun _:Fin 3=>Lp (Lp ℂ 2 μ) 2 (volume:Measure S))

def shift (c:S):Z→ₗᵢ[ℂ] Z:=Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume c)
theorem shift_ae (c:S) (v:Z):
    ⇑(shift c v)=ᵐ[volume] fun x=>v (x+c):=Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right volume c)

theorem shift_cancel (c:S) (v:Z):shift c (shift (-c) v)=v:=by
  apply Lp.ext
  filter_upwards [shift_ae c (shift (-c) v),
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae (shift_ae (-c) v)]
    with x h g
  rw [h];simpa using g

def shifts (c:S):A3→ₗᵢ[ℂ] A3 where
  toFun v:=WithLp.toLp 2 (fun i=>shift c (v i))
  map_add' u v:=PiLp.ext fun i=>(shift c).map_add (u i) (v i)
  map_smul' r v:=PiLp.ext fun i=>(shift c).map_smul r (v i)
  norm_map' v:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ v]
    exact Finset.sum_congr rfl fun i _=>congrArg (fun b:ℝ=>b^2) ((shift c).norm_map (v i))

def push (c:S):A3 ≃ₗᵢ[ℂ] A3:=LinearIsometryEquiv.ofSurjective (shifts c)
  (fun v=>⟨shifts (-c) v,PiLp.ext fun i=>shift_cancel c (v i)⟩)

theorem push_ae (c:S) (v:A3) (i:Fin 3):
    ⇑(push c v i)=ᵐ[volume] fun x=>v i (x+c):=shift_ae c (v i)

theorem push_cancel (c:S) (v:A3): push (-c) (push c v)=v:=by
  apply PiLp.ext;intro i
  simpa using shift_cancel (-c) (v i)


end UV.Conversion

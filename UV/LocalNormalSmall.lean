import UV.LocalNormalRegion
import UV.LocalNormalTestForm

/-! A uniform infinitesimal estimate across all finite regions, preserved under finite summation. This permits all spin matrix entries and any finite combination of first derivatives. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.WilsonForm UV.PauliFierz.Spectral ContinuousLinearMap
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}

variable {b b':Region→D→D→ℂ}

def Small (ι:D→ₗ[ℂ] X) (q:D→D→ℂ) (b:Region→D→D→ℂ):Prop:=
  (∀ B,Pairing (b B)) ∧ ∀ ε:ℝ,0<ε→∃ C:ℝ,0≤C ∧
    ∀ B v,|(b B v v).re|≤ε*(q v v).re+C*B.V*‖ι v‖^2

theorem Small.add (x:Small ι q b) (y:Small ι q b'):Small ι q (fun B v w=>b B v w+b' B v w):=by
  refine ⟨fun B=>(x.1 B).plus (y.1 B),fun ε p=>?_⟩
  obtain ⟨C,i,h⟩:=x.2 _ (half_pos p)
  obtain ⟨A,l,w⟩:=y.2 _ (half_pos p)
  refine ⟨C+A,by positivity,fun B v=>?_⟩
  rw [Complex.add_re]
  exact (abs_add_le ..).trans ((add_le_add (h B v) (w B v)).trans_eq (by ring))

theorem small_sum {I:Type} (s:Finset I) (u:I→Region→D→D→ℂ)
    (a:Principal ι q) (e:∀ i,Small ι q (u i)):
    Small ι q (fun B x y=>∑ i∈s,u i B x y):=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    refine ⟨fun _=>⟨by simp,by simp,by simp⟩,fun ε p=>⟨0,le_rfl,fun B v=>?_⟩⟩
    simpa using mul_nonneg p.le (a.nn v)
  | @insert i s h ih=>
    simp only [Finset.sum_insert h]
    exact (e i).add ih


end UV.LocalNormal

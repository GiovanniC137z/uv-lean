import UV.OpticalAngularVacuumProfile

/-! The actual normal-to-vacuum embeddings are bounded linear maps, for both radial components and weighted polar data. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
open UV.ContinueCollarHSIdentity

variable (n:ℕ)

theorem radial_ae_input {p:ℝ→Prop} (q:∀ᵐ x ∂radialMeasure,p x):∀ᵐ x ∂dr,p x:=by
  rw [show dr=radialMeasure from radial_measure_eq_open.symm]
  exact q

def radialLinear:RadialL2→ₗ[ℂ]Block n where
  toFun v:=radialKet v n
  map_add' v w:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (radialKet v n) (radialKet w n),
      (radial_mem (v+w) n).coeFn_toLp,(radial_mem v n).coeFn_toLp,(radial_mem w n).coeFn_toLp,
      radial_ae_input (Lp.coeFn_add v w)] with r h a b c k
    rw [h,Pi.add_apply,radialKet,radialKet,radialKet,a,b,c,
      radialEmpty,radialEmpty,radialEmpty,k,Pi.add_apply,add_smul]
  map_smul' t v:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul t (radialKet v n),(radial_mem (t • v) n).coeFn_toLp,
      (radial_mem v n).coeFn_toLp,radial_ae_input (Lp.coeFn_smul t v)] with r h a b k
    rw [RingHom.id_apply,h,Pi.smul_apply,radialKet,radialKet,a,b,radialEmpty,radialEmpty,k,
      Pi.smul_apply,smul_eq_mul,mul_smul]

def radialMap:RadialL2→L[ℂ]Block n:=(radialLinear n).mkContinuous 1 (by
    intro v
    rw [one_mul]
    change ‖radialKet v n‖≤‖v‖
    exact le_of_sq_le_sq (radial_mass v n).le (norm_nonneg _))

variable {I:Type}
abbrev Tuple (I:Type):=lp (fun _:I=>RadialL2) 2
def coordinate (i:I):Tuple I→ₗ[ℂ]RadialL2 where
  toFun v:=v i
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def projected (i:I):Tuple I→L[ℂ]Block n:=(radialMap n).comp ((coordinate i).mkContinuous 1 (by
  intro v
  rw [one_mul]
  exact lp.norm_apply_le_norm (by norm_num) v i))

def polarLinear (j:ℤ):Model.State→ₗ[ℂ]Block n where
  toFun v:=ket v n j
  map_add' v w:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (ket v n j) (ket w n j),
      (empty_mem (v+w) n j).coeFn_toLp,(empty_mem v n j).coeFn_toLp,
      (empty_mem w n j).coeFn_toLp,mode_add v w j] with r h a b c k
    rw [h,Pi.add_apply,ket,ket,ket,a,b,c,emptyColumn,emptyColumn,emptyColumn,k,add_smul]
  map_smul' t v:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul t (ket v n j),(empty_mem (t • v) n j).coeFn_toLp,
      (empty_mem v n j).coeFn_toLp,mode_scale v t j] with r h a b k
    rw [RingHom.id_apply,h,Pi.smul_apply,ket,ket,a,b,emptyColumn,emptyColumn,k,mul_smul]

def polarMap (j:ℤ):Model.State→L[ℂ]Block n:=(polarLinear n j).mkContinuous 1 (by
  intro v
  have t:=all_angular v n
  rw [one_mul]
  exact le_of_sq_le_sq ((t.summable.le_tsum j (fun _ _=>sq_nonneg _)).trans_eq t.tsum_eq)
    (norm_nonneg _))

end UV.WilsonForm.AngularVacuum

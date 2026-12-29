import UV.CriticalWilsonShifted
import UV.CriticalWilsonOrderProduct

/-! The electric derivatives commute with every ordered list of directions, jointly continuously in charge and amplitudes. Both the original and singly divided integrals use one and the same zero-source mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground) (F:Family I)
local notation "Z" => (DepthPoint × Sample)
variable (a:B.Admitted G)

variable {n:ℕ} (p:B.RangeOrder G n) (L:List (I→ℝ))
include p

theorem value_order {Y:Sample→ℂ} (k:Insert Y):
    ContDiff ℝ n (B.value v w G Y):=by
  rcases p with ⟨s,b⟩|s
  · exact (B.twice v w G k s).1.of_le (by exact_mod_cast b)
  exact contDiff_infty.mp (B.all_orders v w G k s).1 n

theorem shifted_order (x:E):ContDiff ℝ n (B.integrated v w G F x) ∧
    ContDiff ℝ n (B.varied v w G F L x):=by
  rw [(B.variation_change v w G F p.admits L x).1,B.integrated_change v w G F p.admits]
  exact ⟨B.value_order v w G p (F.lawful.insert x),B.value_order v w G p ((F.lawful.many L).insert x)⟩

theorem vacuum_inv:ContDiff ℝ n (fun e=>(B.vacuum G e)⁻¹):=
  (B.value_order (l:=0) Fin.elim0 Fin.elim0 G p (constant_insert 1)).inv (B.nonzero G p.admits)

theorem mixed_raw:
    MixedOrder L (B.integrated v w G F) (B.varied v w G F L) n:=by
  have d: B.varied v w G F L=fun x=>B.value v w G (varyMany L F.change x):=
    funext fun x=>(B.variation_change v w G F p.admits L x).1
  rw [d,B.integrated_change v w G F p.admits]
  constructor
  · intro e
    simp_rw [fun x=>B.charge_native v w G p (F.lawful.insert x)]
    exact B.native_smooth v w G F.lawful (Or.inl p)
  · intro e
    simp_rw [fun x=>B.charge_native v w G p ((F.lawful.many L).insert x)]
    exact (B.mixed_charge v w G F.lawful p L).1 e
  · simp_rw [fun x=>B.charge_native v w G p ((F.lawful.many L).insert x)]
    exact B.joint_order v w G (F.lawful.many L) (B.range_local v w G p)

theorem mixed_quotient:
    MixedOrder L (B.ratio v w G F) (B.relative v w G F L) n:=by
  have d:B.relative v w G F L=fun x=>B.varied v w G F L x*(fun e=>(B.vacuum G e)⁻¹):=by
    funext x e
    have h:=B.variation_change v w G F p.admits L x
    rw [h.1,h.2,normalized,Pi.mul_apply,div_eq_mul_inv]
  have r:B.ratio v w G F=fun x=>B.integrated v w G F x*(fun e=>(B.vacuum G e)⁻¹):=by
    funext x e
    rw [ratio,Pi.mul_apply,div_eq_mul_inv]
  rw [d,r]
  exact mixed_product _ (B.vacuum_inv G p) (fun x=>(B.shifted_order v w G F p L x).1)
    (fun x=>(B.shifted_order v w G F p L x).2) (fun _ i=>B.mixed_raw v w G F (p.lower i) L)

end Chords
end UV.CriticalWilson

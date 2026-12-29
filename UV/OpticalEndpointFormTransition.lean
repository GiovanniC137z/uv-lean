import UV.OpticalEndpointFormProbe
import UV.OpticalEndpointFormOrthTest

/-! The full form couples the bare vacuum and the selected pair only through the exact linear hopping term. Their physical inner product is zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
variable (s:M.E.detPower<2)

theorem orth_bright (v:C ℂ):piece (vac 1) (place bright v)=0:=by
  apply Subtype.ext;funext r
  exact Finsupp.single_eq_of_ne (Ne.symm bright_ne)

theorem dark (x v:C ℂ):
    ⟪entrance d 1 (place bright v),entrance d 1 (place (vac 1) x)⟫=0:=by
  rw [←inner_conj_symm,show entrance d 1=joint d (fibres 1) from rfl,slot_inner,
    orth_bright,map_zero,inner_zero_right,map_zero]

theorem dark_diag (x v:C ℂ):
    diag M d j e 1 (place bright v) (place (vac 1) x)=0:=by
  rw [←(diagonal_p M d j e 1).swap,blank_entry,orth_bright,(positive_tests (bare_p d j).toPairing _).2,
    map_zero]

theorem transition (g t:ℝ) (x:C ℂ) {f:ℝ→ℝ} (u:realCore f):
    fieldQ M d j e s one_unit g t (place bright (testReal u)) (place (vac 1) x)=
      (g:ℂ)*⟪viewer (signature (turn M 1) d e s) u,rad d x⟫:=by
  rw [fieldQ,shifted,dark,dark_diag,linear_hop M d e s one_unit g,zero_add,mul_zero,add_zero,
    hop,detect_hop]

theorem vacuum_limit {x:ℕ→C ℂ} (u:∀ i,‖rad d (x i)‖=1)
    (v:Chart.Space (Hilbert (fibres 1)))
    (w:Tendsto (fun i=>entrance d 1 (place (vac 1) (x i))) atTop (𝓝 v)):
    ∃ z:Chart.Space ℂ,Tendsto (fun i=>rad d (x i)) atTop (𝓝 z) ∧ ‖z‖=1:=by
  have q:CauchySeq (fun i=>rad d (x i)):=by
    have a:=w.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at a ⊢
    exact a.congr' (.of_forall fun j=>by
      dsimp only
      rw [dist_eq_norm,dist_eq_norm,←map_sub (entrance d 1),←map_sub (place _),
        ←map_sub (rad d),show entrance d 1=joint d (fibres 1) from rfl,slot_norm])
  obtain ⟨z,b⟩:=cauchySeq_tendsto_of_complete q
  exact ⟨z,b,tendsto_nhds_unique b.norm (tendsto_const_nhds.congr' (.of_forall fun i=>(u i).symm))⟩

end Lowest

end UV.WilsonForm

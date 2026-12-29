import UV.MagneticConversionHamiltonian

/-! The inverse at positive shift commutes with all three translations and the vacuum of the two annihilators remains an eigenvector with eigenvalue zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {F:Free μ}
namespace Interaction
variable (B:Interaction F Y)
local notation "W" => WithLp 2 (X × WithLp 2 (X × Y))
open ContinuousLinearMap UV.PauliFierz.Spectral


theorem translated {u w:X} (h:B.H u w) (c:S):B.H (F.U c u) (F.U c w):=by
  obtain ⟨T,g⟩:=B.move c
  obtain ⟨v,rfl,b⟩:=(B.variational u w).mp h
  let a:B.Space:=⟨WithLp.toLp 2 (F.U c v.val.fst,WithLp.toLp 2
    (F.U c v.val.snd.fst,T v.val.snd.snd)),(B.root v).move c,(g _ _).mpr (B.graph_mem v)⟩
  refine (B.variational ..).mpr ⟨a,rfl,?_⟩
  intro z
  have k:(F.U (-c) z.val.fst,T.symm z.val.snd.snd)∈B.graph:=by
    rw [←g,←F.U_add,add_neg_cancel,F.U_zero,T.apply_symm_apply]
    exact B.graph_mem z
  let d:B.Space:=⟨WithLp.toLp 2 (F.U (-c) z.val.fst,WithLp.toLp 2
    (F.U (-c) z.val.snd.fst,T.symm z.val.snd.snd)),(B.root z).move (-c),k⟩
  have r:=b d
  have s (x y:Y):⟪T.symm x,y⟫=⟪x,T y⟫:=by rw [←T.inner_map_map (T.symm x) y,T.apply_symm_apply]
  change ⟪z.val,a.val⟫=_
  change ⟪d.val,v.val⟫=⟪F.U (-c) z.val.fst,w+v.val.fst⟫ at r
  simp only [a,d,WithLp.prod_inner_apply,WithLp.ofLp_toLp,incl_eq,F.U_move,
    neg_neg,s,←map_add] at r ⊢
  exact r

theorem commute (c:S) (v:X):B.R (F.U c v)=F.U c (B.R v):=by
  have p:=B.translated (B.recover v) c
  rw [H,map_sub,sub_add_cancel] at p
  exact p

theorem vacuum {v:X} (h:F.Root v 0) (k:(v,0)∈B.graph):B.H v 0:=by
  refine (B.variational ..).mpr ⟨⟨WithLp.toLp 2 (v,WithLp.toLp 2 (0,0)),h,k⟩,rfl,?_⟩
  intro z
  change ⟪z.val,WithLp.toLp 2 (v,WithLp.toLp 2 ((0:X),(0:Y)))⟫=_
  simp [WithLp.prod_inner_apply,incl_eq]


end Interaction
end UV.Conversion

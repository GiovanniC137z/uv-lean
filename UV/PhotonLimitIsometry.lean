import UV.PhotonLimitAerialFace

/-! The real clock attached to each signed spatial, quadrature and vector index is an isometric and orthogonal copy of the full time noise. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


open scoped Classical
def line (k:Mode) (j:Port):Signal→ₗᵢ[ℝ] Input where
  toFun:=place k j
  map_add' u v:=by
    ext i
    simp only [lp.coeFn_add,Pi.add_apply,place_apply,aerial,inner_add_right]
    split <;> simp
  map_smul' c v:=by
    ext i
    simp only [lp.coeFn_smul,Pi.smul_apply,place_apply,aerial,real_inner_smul_right,
      smul_eq_mul,RingHom.id_apply]
    split <;> simp
  norm_map' u:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (slot_sum _).unique (aerial_norm k j u)

theorem places (k l:Mode) (a b:Port) (u v:Signal):
    ⟪place k a u,place l b v⟫=if k=l ∧ a=b then ⟪u,v⟫ else 0:=by
  split
  · rename_i e
    rw [e.1,e.2]
    exact (line ..).inner_map_map _ _
  rename_i e
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g:=fun _=>0) (fun i=>?_)).trans tsum_zero
  simp only [place_apply,aerial]
  split_ifs with x y y
  · exact (e ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩).elim
  all_goals simp

theorem tap_cont (S:Cell) (k:Mode) (a:Ray):Continuous (S.tap k a):=
  (line k (ray a)).continuous.comp (source_cont _)

theorem taps (S:Cell) (k l:Mode) (a b:Ray) (t s:ℝ):
    ⟪S.tap k a t,S.tap l b s⟫=
      if k=l ∧ a=b then exp (-freq S.R k*|t-s|)/(2*freq S.R k) else 0:=by
  rw [tap,tap,places]
  have h:ray a=ray b ↔ a=b:=by simp [ray,Prod.ext_iff]
  simp only [h]
  split
  · rename_i e
    obtain ⟨rfl,_⟩:=e
    exact green _ _ _
  rfl


end Cell
end UV.PhotonLimit

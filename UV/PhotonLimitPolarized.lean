import UV.PhotonLimitTimeMatrices

/-! Restoration of the physical equal-time scale for each transverse unit vector. The exceptional set is chosen before the polarization. -/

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
open Parameters Mesh ConvexLimit
namespace Family
variable {P:Parameters} {C q:ℝ} {G:Family P C q}
namespace Average
variable (W:G.Average) {u:Spatial}

def physical (u v:Spatial) (t:ℝ):=W.kernel u v v t/(2*‖u‖)

theorem mode (b:W.GoodPoint u) (v:UnitVector Spatial) (e:⟪u,v.val⟫=0):
    Spectral.Mode (W.physical u v.val) ‖u‖ (δ C q) where
  pos:=norm_pos_iff.mpr b.1
  small:=G.small
  nn:=P.δ_nn G.bound q
  con:=(W.approach b _ _).1.div_const _
  even t:=by rw [physical,W.even b];rfl
  hank:=by
    have a:=norm_pos_iff.mpr b.1
    constructor
    · refine ⟨slope (δ C q)*‖v.val‖*(slope (δ C q)*‖v.val‖)/(2*‖u‖),fun t _=>?_⟩
      rw [physical,abs_div,abs_of_pos (by positivity : 0<2*‖u‖)]
      exact div_le_div_of_nonneg_right (W.size b _ _ _) (by positivity)
    intro I _ t w p
    simpa only [Spectral.quad,physical,←Finset.sum_div,←mul_div_assoc] using
      div_nonneg (W.quad b v.val t w p) (by positivity:0≤2*‖u‖)
  both:=by
    intro I _ t w
    have a:=norm_pos_iff.mpr b.1
    have g:=W.toe b v.val t w
    have z:=And.intro (div_le_div_of_nonneg_right g.1 (by positivity:0≤2*‖u‖))
      (div_le_div_of_nonneg_right g.2 (by positivity:0≤2*‖u‖))
    simp only [Spectral.toe,physical,core,trans_fixed e,real_inner_self_eq_norm_sq,
      v.property,one_pow,one_mul,Spectral.base,mul_div_assoc,Finset.sum_div] at z ⊢
    exact z

theorem spectrum:∀ᵐ u:Spatial ∂volume,u≠0 ∧ ∀ v:UnitVector Spatial,⟪u,v.val⟫=0→
    Spectral.Spectrum (W.physical u v.val) ‖u‖ (δ C q):=by
  filter_upwards [W.full] with u b
  exact ⟨b.1,fun v e=>(W.mode b v e).spectrum⟩

end Average

end Family
end Cell
end UV.PhotonLimit

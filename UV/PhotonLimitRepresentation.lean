import UV.PhotonLimitProfileLimit
import UV.PhotonLimitPolarized

/-! Spatial Fourier identity for the same field, combined with the positive squared-frequency conclusion. No normalization of a canonical commutator is inserted. -/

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

theorem two_point (v x y:Spatial) (t s:ℝ):
    ⟪G.X (t,x,v),G.X (s,y,v)⟫=∫ u,Mesh.amplitude (x-y) u*W.kernel u v v (t-s):=by
  have a:Tendsto (fun i=>∫ u,wave (G:=G) v (x-y) (t-s) i u) atTop
      (𝓝 ⟪G.X (t,x,v),G.X (s,y,v)⟫):=by
    refine ((G.reads (t,x,v)).pair (G.reads (s,y,v))).congr fun i=>?_
    exact (G.D i).density (G.cmp i) G.small v x y t s
  have b:=W.integrated v (x-y) (t-s)
  simp_rw [W.integral_formula] at b
  exact tendsto_nhds_unique (avg_limit W.late W.B a) b

theorem physical_integral (v x y:Spatial) (t s:ℝ):
    ⟪G.X (t,x,v),G.X (s,y,v)⟫=
      ∫ u,(2*π)⁻¹ ^3*smooth u^2*cos ⟪u,x-y⟫*W.physical u v (t-s):=by
  rw [W.two_point]
  apply integral_congr_ae
  filter_upwards [no_zero] with u h
  have :=norm_pos_iff.mpr h
  rw [Mesh.amplitude,fuel,Mesh.coeff,physical]
  field_simp

theorem spectral_identity:
    (∀ (v x y:Spatial) (t s:ℝ),⟪G.X (t,x,v),G.X (s,y,v)⟫=
      ∫ u,(2*π)⁻¹ ^3*smooth u^2*cos ⟪u,x-y⟫*W.physical u v (t-s)) ∧
    (∀ᵐ u:Spatial ∂volume,u≠0 ∧ ∀ v:UnitVector Spatial,⟪u,v.val⟫=0→
      Spectral.Spectrum (W.physical u v.val) ‖u‖ (δ C q)):=
  ⟨W.physical_integral,W.spectrum⟩

end Average

end Family
end Cell
end UV.PhotonLimit

import UV.HeatLinkContactTaylor

/-! Pointwise limits of real parameter curves with uniform first and second derivative bounds. Every cluster point of the slopes is the derivative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} {l : Filter I} [l.NeBot]

variable [ProperSpace E]

theorem slopes {f : ℝ → E} {u g h : I → ℝ → E} {C M : ℝ} (hc : 0 ≤ C)
    (df : ∀ i x, HasDerivAt (u i) (g i x) x) (dg : ∀ i x, HasDerivAt (g i) (h i x) x)
    (b : ∀ i x, ‖h i x‖ ≤ C) (a : ∀ i x, ‖g i x‖ ≤ M)
    (p : ∀ z, Tendsto (fun i => u i z) l (𝓝 (f z))) (x : ℝ) :
    HasDerivAt f (deriv f x) x ∧ Tendsto (fun i => g i x) l (𝓝 (deriv f x)) := by
  let v : I → E := fun i => g i x
  have uniq (d : E) (j : MapClusterPt d l v) : d = deriv f x := by
    haveI : (comap v (𝓝 d) ⊓ l).NeBot := neBot_inf_comap_iff_map'.mpr j
    have q : Tendsto v (comap v (𝓝 d) ⊓ l) (𝓝 d) := tendsto_comap.mono_left inf_le_left
    exact (limit_slope (fun i => taylor hc (df i) (dg i) (b i) x)
      (fun z => (p z).mono_left inf_le_right) q).deriv.symm
  have t : Tendsto v l (𝓝 (deriv f x)) := by
    apply (isCompact_closedBall (0:E) M).tendsto_nhds_of_unique_mapClusterPt
    · exact Eventually.of_forall fun i => by
        simpa [v,Metric.mem_closedBall] using a i x
    · exact fun d _ j => uniq d j
  exact ⟨limit_slope (fun i => taylor hc (df i) (dg i) (b i) x) p t,t⟩


end UV.SlabPhoton.Contact

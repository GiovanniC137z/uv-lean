import UV.ZeroKuboVacLiftSum

/-! Fubini on the slab with a nonnegative integrand. Interior carrier vertices are enlarged to the full time line. The root remains in the physical preparation interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ} (hr : 0<R) (L : ℝ)
abbrev law (L R : ℝ) (n : ℕ) := traceLaw (slab L R) n

instance (L R : ℝ) (n : ℕ) : IsFiniteMeasure (law L R n) := by
  unfold law traceLaw
  infer_instance

theorem first_vertex (L R : ℝ) (n : ℕ)
    {G : Walk (n+1) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v,G v ∂law L R (n+1)) =
    ∫⁻ z,∫⁻ v,G (rootJoin z v) ∂law L R n ∂slab L R := by
  have hm := split_law (slab L R) n
  have hm' : MeasurePreserving (Function.uncurry (rootJoin (n:=n)))
      ((slab L R).prod (law L R n)) (law L R (n+1)) := by
    rw [show Function.uncurry (rootJoin (n:=n))=(split n).symm from funext fun z =>
      (split_join z.1 z.2).symm]
    exact hm.symm
  rw [←hm'.lintegral_comp hG]
  exact lintegral_prod _ (hG.comp hm'.measurable).aemeasurable

def asRing (R : ℝ) (F : Step → Walk (n+1) → ℝ≥0∞) (w : Wind) (z : Step) (d : Walk n) :=
  F z (ringWalk R w d)

include hr in
theorem unroll {F : Step → Walk (n+1) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∑' w,∫⁻ v,F (v 0) (cycle R w v) ∂law L R (n+1)) ≤
    ∑' w,∫⁻ d,∫⁻ z,F z (ringWalk R w d) ∂slab L R := by
  have hm (w) : Measurable (fun v : Walk (n+1) => F (v 0) (cycle R w v)) :=
    hF.comp ((measurable_pi_apply 0).prodMk (cycle_cont R w).measurable)
  have hi (w) : Measurable (Function.uncurry (asRing R F w)) :=
    hF.comp (measurable_fst.prodMk ((ring_cont ..).measurable.comp measurable_snd))
  rw [←lintegral_tsum (fun w => (hm w).aemeasurable),
    first_vertex L R n (Measurable.ennreal_tsum hm)]
  apply le_trans (b:=∫⁻ z, ∑' w,∫⁻ d,asRing R F w z d ∂volume ∂slab L R)
  · apply lintegral_mono
    intro z
    have he : Measurable (F z) :=
      hF.comp (measurable_const.prodMk measurable_id)
    apply le_trans _ (free_ring hr z he).le
    exact lintegral_mono' (product_le L R n) (fun v => le_rfl)
  rw [lintegral_tsum (fun w => (hi w).lintegral_prod_right.aemeasurable)]
  apply le_of_eq
  apply tsum_congr
  intro w
  exact lintegral_lintegral_swap (hi w).aemeasurable

end UV.SlabPhoton.Vacuum

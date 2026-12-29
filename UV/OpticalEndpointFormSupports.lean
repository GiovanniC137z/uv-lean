import UV.OpticalEndpointFormFaithful

/-! Cutoff localization inside the open radial interval preserves global regularity of the flux, even if the profile has no smooth extension to zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}


theorem dWithin {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x:ℝ→F} (h:tsupport x⊆interval):tsupport (deriv x)⊆interval:=
  (closure_minimal support_deriv_subset (isClosed_tsupport x)).trans h

theorem smoothInside {f:ℝ→ℝ} (p:ContDiffOn ℝ ∞ f interval) {x:ℝ→S}
    (a:ContDiff ℝ ∞ x) (h:tsupport x⊆interval):ContDiff ℝ ∞ (fun r=>f r • x r):=by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr:r∈interval
  · exact (p.contDiffAt (isOpen_Ioo.mem_nhds hr)).smul a.contDiffAt
  apply (contDiffAt_const (c:=(0:S))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@h r) hr)] with t e
  change x t=0 at e
  simp [e]

theorem support_cut {F:Type} [NormedAddCommGroup F] {x:ℝ→F} (h:tsupport x⊆interval):
    HasCompactSupport x:=isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.trans Ioo_subset_Icc_self)

theorem continuousInside {f:ℝ→ℝ} (p:ContinuousOn f interval) {x:ℝ→S}
    (a:Continuous x) (h:tsupport x⊆interval):Continuous (fun r=>f r • x r):=by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr:r∈interval
  · exact (p.continuousAt (isOpen_Ioo.mem_nhds hr)).smul a.continuousAt
  apply (continuousAt_const (y:=(0:S))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@h r) hr)] with t e
  change x t=0 at e
  simp [e]

theorem positive_tests {V:Type} [AddCommGroup V] [Module ℂ V] {q:V→V→ℂ}
    (p:Pairing q) (x:V):q 0 x=0 ∧ q x 0=0:=by
  have e:q 0 x=0:=by
    have a:=p.add 0 0 x
    rwa [zero_add,left_eq_add] at a
  exact ⟨e,by rw [←p.swap,e,map_zero]⟩

end UV.WilsonForm

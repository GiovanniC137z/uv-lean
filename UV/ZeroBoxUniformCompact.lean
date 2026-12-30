import UV.ZeroBoxDerivedEndpoints

/-! Convergence along every moving sequence implies local uniform convergence and continuity of the limit. No regularity of a sampled grid function is assumed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]

def Moving (u : ℕ → X → ℂ) (f : X → ℂ) :=
  ∀ (i : ℕ → ℕ), Tendsto i atTop atTop → ∀ (z : ℕ → X) (x : X), Tendsto z atTop (𝓝 x) →
    Tendsto (fun n => u (i n) (z n)) atTop (𝓝 (f x))

namespace Moving
variable {u : ℕ → X → ℂ} {f : X → ℂ} (h : Moving u f)
include h

theorem local_estimate (x : X) {ε : ℝ} (he : 0 < ε) :
    ∃ S ∈ 𝓝 x, (∀ y ∈ S, dist (f y) (f x) ≤ ε) ∧
      ∀ᶠ i in atTop, ∀ y ∈ S, dist (u i y) (f x) < ε := by
  have ht : Tendsto (fun p : ℕ × X => u p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
    tendsto_iff_seq_tendsto.mpr (fun p hp => h _ hp.fst _ x hp.snd)
  obtain ⟨a,ha,b,hb,k⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp ht ε he)
  refine ⟨{y | b y},hb,fun y hy => ?_,ha.mono (fun i hi y hy => k hi hy)⟩
  have hs : Tendsto (fun i => u i y) atTop (𝓝 (f y)) :=
    h id tendsto_id (fun _ => y) y tendsto_const_nhds
  exact le_of_tendsto (hs.dist (tendsto_const_nhds (x:=f x)))
    (ha.mono fun i hi => (k hi hy).le)

theorem continuous : Continuous f := by
  refine continuous_iff_continuousAt.mpr (fun x => Metric.continuousAt_iff'.mpr ?_)
  intro ε he
  obtain ⟨S,hs,hf,_⟩ := h.local_estimate x (half_pos he)
  filter_upwards [hs] with y hy
  exact (hf y hy).trans_lt (half_lt_self he)

theorem compact [CompactSpace X] : TendstoUniformly u f atTop := by
  apply tendstoUniformlyOn_univ.mp
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr (fun ε he x _ => ?_)
  obtain ⟨S,hs,hf,hu⟩ := h.local_estimate x (half_pos he)
  refine ⟨S,by rwa [nhdsWithin_univ],?_⟩
  filter_upwards [hu] with i hi
  intro y hy
  exact (dist_triangle _ (f x) _).trans_lt
    ((add_lt_add_of_le_of_lt (hf y hy) (by rw [dist_comm];exact hi y hy)).trans_eq (add_halves ε))

end Moving

end UV.BoxLimit.Uniform

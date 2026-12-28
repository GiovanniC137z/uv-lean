import UV.ZeroKuboVacAverage
import UV.ZeroKuboVacInterchange

/-! All polygons and the Gaussian expectation. The convergent path prices allow the entire logarithm to pass to the limit in L¹. One common cofinal subsequence suffices for the weight and every test. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)

include hs hg hR
theorem log_L1 :
    Tendsto (fun n => ∫ x,|logProj hr m σ g a L q n x -
      view (actual hr ha) m σ g R L q x| ∂white Key) atTop (𝓝 0) := by
  have he (n : ℕ) (x : Sample) :
      |logProj hr m σ g a L q n x-view (actual hr ha) m σ g R L q x|=
        ‖∑' k,gap hr ha m σ g L q n k x‖ := by
    have h (V : View) (hv : good V) : Summable (fun k => seriesTerm V m σ g R L q k x) :=
      series_sum hs hg hR L q (at_meas hv x)
    rw [←restore hr L q m σ g a n x,Real.norm_eq_abs]
    unfold gap
    rw [(h _ (limited_good hr a n)).tsum_sub (h _ (exact_meas hr ha))]
    unfold view logAt seriesTerm
    rw [show ∀ a b : ℝ,-a - -b=-(a-b) from fun a b => by ring,abs_neg]
  simp_rw [he]
  exact interchange ((price_sum hs hg hR).mul_left (2*capacity L R))
    (fun n k => gap_int hr ha hs hg hR L q k n)
    (fun n k => gap_le hr ha hs hg hR L q k n)
    (gap_limit hr ha hs hg hR L q)

theorem weight_limit_ae :
    ∃ u : ℕ → ℕ,Tendsto u atTop atTop ∧
      ∀ᵐ x ∂white Key,Tendsto (fun i => weightProj hr m σ g a L q (u i) x)
        atTop (𝓝 (matter hr ha m σ g L q x)) := by
  have hs' (i : ℕ) : ∃ n, i≤n ∧
      (∫ x,|logProj hr m σ g a L q n x-view (actual hr ha) m σ g R L q x| ∂white Key)
        ≤ (1/2:ℝ)^i := by
    apply Eventually.exists (f:=atTop)
    exact (eventually_ge_atTop i).and
      ((log_L1 hr ha hs hg hR L q).eventually (ge_mem_nhds (by positivity)))
  choose u hu hv using hs'
  refine ⟨u,tendsto_atTop_mono hu tendsto_id,?_⟩
  have hi (n) : Integrable (logProj hr m σ g a L q n) (white Key) := by
    rw [←show view (limited hr a n) m σ g R L q = logProj hr m σ g a L q n from
      funext (restore hr L q m σ g a n)]
    exact view_int (limited_good hr a n) hs hg hR L q
  have h := close_abs (f:=fun i => logProj hr m σ g a L q (u i))
    (g:=view (actual hr ha) m σ g R L q)
    (fun i => ((hi (u i)).sub (view_int (exact_meas hr ha) hs hg hR L q)).abs) hv
  exact h.mono fun _ hx => hx.rexp

end UV.SlabPhoton.Vacuum

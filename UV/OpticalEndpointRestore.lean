import UV.OpticalEndpointSingle

/-! Exact one-mark charged-loop representation. The Fourier integral restores the seam, and Fubini with the ordered return then recovers the original single marked trace. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)

variable {X : Type} [MeasurableSpace X] {n : ℕ}

def spliceProduct (H : M.Vertex X n) (E : M.Edge X n) (A B : Bundle n)
    (q : M.Base X n) (k : Site) (t s : ℝ) :=
  M.extra (q,t,k)*(M.contact H A B q k s*E.value ((q,t,k),M.clip s))

theorem swap_times (H : M.Vertex X n) (E : M.Edge X n) (A B : Bundle n)
    (q : M.Base X n) (k : Site) (h : M.inside q.1) :
    Integrable (Function.uncurry (M.spliceProduct H E A B q k)) (M.slab.prod M.slab) := by
  have l:=M.symbol_cont.comp (q.1.val.continuous.prodMk (continuous_const (y:=M.charged k)))
  have j:=Complex.continuous_ofReal.comp l
  have x : Continuous (fun t=>M.extra (q,t,k)) := j
  obtain ⟨c,b⟩:=isCompact_Icc.exists_bound_of_continuousOn
    (x.continuousOn (s:=Icc (0:ℝ) M.T))
  obtain ⟨m,d,u⟩:=M.freeze H A B q k h
  have y : Measurable (fun z : ℝ × ℝ=>((q,z.1,k),M.clip z.2)) :=
    (measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk
      (M.clip_m.comp measurable_snd)
  have a:= (x.measurable.comp measurable_fst).mul ((m.comp measurable_snd).mul (E.m.comp y))
  refine Integrable.of_bound a.aestronglyMeasurable (c*(d*M.price E.order q.1)) ?_
  have t0 : ∀ᵐ z : ℝ × ℝ ∂M.slab.prod M.slab,z.1∈Ioc (0:ℝ) M.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [t0] with z hz
  have e:=E.local_bound ((q,z.1,k),M.clip z.2) h
  rw [pay,←ofReal_norm_eq_enorm,ENNReal.ofReal_le_ofReal_iff (M.price_nn _ _)] at e
  change ‖M.extra (q,z.1,k)*(M.contact H A B q k z.2*E.value ((q,z.1,k),M.clip z.2))‖≤_
  rw [norm_mul,norm_mul]
  exact mul_le_mul (b z.1 (Ioc_subset_Icc_self hz)) (mul_le_mul (u _) e (norm_nonneg _)
    ((norm_nonneg _).trans (u z.2))) (by positivity)
    ((norm_nonneg _).trans (b _ (Ioc_subset_Icc_self hz)))

theorem single_restored (H : M.Vertex X n) (A B : Bundle n)
    (φ : M.Phase X) (i : Bool) :
    ∃ E : M.Edge X n,M.Graph X n A.ids B.ids (M.slab.prod (Measure.count.prod volume))
      (M.singleTrace H E A B) ∧ ∀ q : M.Base X n, M.inside q.1→∀ k : Site,
      (∫ t,∫ ξ,M.singleTrace H E A B (q,t,k,ξ) ∂volume ∂M.slab) =
      ∫ s,M.unsplit (some H) A B (q,s,k)*
        M.G q.1 (φ.value (q.1,q.2.1)) k i (!i) s s ∂M.slab := by
  obtain ⟨E,e⟩:=M.reverse_price φ i n
  refine ⟨E,M.single_graph H E A B,?_⟩
  intro q h k
  simp_rw [M.contact_port H E A B q k h]
  change (∫ t, ∫ s,M.spliceProduct H E A B q k t s ∂M.slab ∂M.slab)=_
  rw [integral_integral_swap (f:=M.spliceProduct H E A B q k) (M.swap_times H E A B q k h)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have v:=Ioc_subset_Icc_self hs
  rw [M.splice q.1 (φ.c _) k i v,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by
    simp only [spliceProduct,contact,e,reverseFlow,M.clip_self v,extra]
    ring

end Model

end UV.OpticalMoment

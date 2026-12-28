import UV.OpticalEndpointBorel
import UV.OpticalEndpointProduct
import UV.OpticalEndpointReadout

/-! Borel amplitude and determinant, including angular phases. Extend the latter by zero off the physical wall, a null set of the neutral law. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open scoped Classical

namespace Model

variable {cal : Bool} (M : Model cal) {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {s t : Ω→ℝ}
    {k : Ω→Site} {φ : Ω→ℝ→ℂ}

theorem field_m (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ)) :
    Measurable (Function.uncurry (fun a=>M.field (p a) (φ a) (k a))) := by
  have v : Measurable (fun z : Ω × ℝ=>(p z.1).val z.2) :=
    M.eval_m (hp.comp measurable_fst) measurable_snd
  have x : Measurable (fun z : Ω × ℝ=>M.charged (k z.1)) :=
    (measurable_of_countable M.charged).comp (hk.comp measurable_fst)
  exact (Complex.continuous_ofReal.measurable.comp
    (M.symbol_cont.measurable.comp (v.prodMk x))).mul ho

theorem G_m (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) (i j : Bool) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun a=>M.G (p a) (φ a) (k a) i j (t a) (s a)) :=
  Flow.green_m M.m M.T (V:=fun a=>M.field (p a) (φ a) (k a)) (M.field_m hp hk ho)
    (fun a=>M.drive_c (p a) (M.charged (k a)) (hu a)) hs ht i j

theorem factor_m (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) :
    Measurable (fun a=>M.factor (p a) (φ a) (k a)) :=
  measurable_const.mul (Flow.y_m M.m (s:=fun _=>M.T) (V:=fun a=>M.field (p a) (φ a) (k a))
    (M.field_m hp hk ho) (fun a=>M.drive_c (p a) (M.charged (k a)) (hu a)) measurable_const)

theorem inside_m : MeasurableSet {p : M.Path|M.inside p} := by
  have e : {p : M.Path|M.inside p} =
      ⋂ t, ⋂ (_ : t∈Icc (0:ℝ) M.T),{p : M.Path|p.val t≤1} := by
    ext p
    simp [inside]
  rw [e]
  exact (isClosed_iInter fun t=> isClosed_iInter fun _=>isClosed_le
    ((continuous_eval_const t).comp continuous_subtype_val) continuous_const).measurableSet

def relative (N : ℕ) (p : M.Path) (φ : ℝ→ℂ) :=
  if M.inside p then M.determinant N p φ else (0:ℂ)

theorem relative_m (N : ℕ) (hp : Measurable p) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) (v : ∀ a t,‖φ a t‖=1) :
    Measurable (fun a=>M.relative N (p a) (φ a)) := by
  obtain ⟨_,_,h⟩:=M.absolute_product
  let f (s : Finset Site) (a : Ω) :=
    if M.inside (p a) then (∏ k∈s,M.factor (p a) (φ a) k)^N else (0:ℂ)
  have mf (s : Finset Site) : Measurable (f s) :=
    Measurable.ite (M.inside_m.preimage hp)
      ((Finset.measurable_prod s (fun k _=>M.factor_m hp (k:=fun _=>k) measurable_const ho hu)).pow_const N)
      measurable_const
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset Site)) mf
  apply tendsto_pi_nhds.mpr
  intro a
  by_cases ha : M.inside (p a)
  · have j : Tendsto (fun s : Finset Site=>∏ k∈s,M.factor (p a) (φ a) k) atTop
        (𝓝 (∏' k,M.factor (p a) (φ a) k)) := (h (p a) ha (φ a) (hu a) (v a)).2.1.hasProd
    simpa only [f,relative,if_pos ha,determinant] using j.pow N
  · simp only [f,relative,if_neg ha]
    exact tendsto_const_nhds

end Model

end UV.OpticalMoment

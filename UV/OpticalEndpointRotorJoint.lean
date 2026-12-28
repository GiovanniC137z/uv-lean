import UV.OpticalEndpointJoint

/-! The static connection is a shared integration variable of the charged Green kernel and of every spatial factor of the infinite determinant. -/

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
variable (M : Model)
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {s t : Ω→ℝ}
    {y : Ω→Spatial} {k : Ω→Site} {φ : Ω→ℝ→ℂ}

theorem varying_field_m (hy : Measurable y) (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ)) :
    Measurable (Function.uncurry (fun a=>(M.placed (y a)).field (p a) (φ a) (k a))) := by
  have v : Measurable (fun z : Ω × ℝ=>(p z.1).val z.2) :=
    M.eval_m (hp.comp measurable_fst) measurable_snd
  have x : Measurable (fun z : Ω × ℝ=>M.momentum (k z.1)+y z.1) :=
    ((measurable_of_countable M.momentum).comp (hk.comp measurable_fst)).add (hy.comp measurable_fst)
  exact (Complex.continuous_ofReal.measurable.comp
    (M.symbol_cont.measurable.comp (v.prodMk x))).mul ho

theorem varying_G_m (hy : Measurable y) (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) (i j : Bool) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun a=>(M.placed (y a)).G (p a) (φ a) (k a) i j (t a) (s a)) :=
  Flow.green_m M.m M.T (V:=fun a=>(M.placed (y a)).field (p a) (φ a) (k a)) (M.varying_field_m hy hp hk ho)
    (fun a=>M.drive_c (p a) ((M.placed (y a)).charged (k a)) (hu a)) hs ht i j

theorem varying_factor_m (hy : Measurable y) (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) :
    Measurable (fun a=>(M.placed (y a)).factor (p a) (φ a) (k a)) :=
  (measurable_const (a:=(exp (-(M.m*M.T)):ℂ))).mul (Flow.y_m M.m (s:=fun _=>M.T) (V:=fun a=>(M.placed (y a)).field (p a) (φ a) (k a))
    (M.varying_field_m hy hp hk ho) (fun a=>M.drive_c (p a) ((M.placed (y a)).charged (k a)) (hu a)) measurable_const)

theorem varying_relative_m (hy : Measurable y) (N : ℕ) (hp : Measurable p) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) (v : ∀ a t,‖φ a t‖=1) :
    Measurable (fun a=>(M.placed (y a)).relative N (p a) (φ a)) := by
  obtain ⟨_,_,h⟩:=M.uniform_absolute_product
  let f (s : Finset Site) (a : Ω) :=
    if M.inside (p a) then (∏ k∈s,(M.placed (y a)).factor (p a) (φ a) k)^N else (0:ℂ)
  have mf (s : Finset Site) : Measurable (f s) :=
    Measurable.ite (M.inside_m.preimage hp)
      ((Finset.measurable_prod s (fun k _=>M.varying_factor_m hy hp (k:=fun _=>k) measurable_const ho hu)).pow_const N)
      measurable_const
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset Site)) mf
  apply tendsto_pi_nhds.mpr
  intro a
  by_cases ha : M.inside (p a)
  · have g : (M.placed (y a)).inside (p a):=ha
    have j : Tendsto (fun s : Finset Site=>∏ k∈s,(M.placed (y a)).factor (p a) (φ a) k) atTop
        (𝓝 (∏' k,(M.placed (y a)).factor (p a) (φ a) k)) := (h (y a) (p a) ha (φ a) (hu a) (v a)).2.1.hasProd
    simpa only [f,relative,if_pos ha,if_pos g,determinant] using j.pow N
  · have g : ¬(M.placed (y a)).inside (p a):=ha
    simp only [f,relative,if_neg ha,if_neg g]
    exact tendsto_const_nhds

end Model

end UV.OpticalMoment

import UV.OpticalEndpointBundlePositive

/-! For a polar-history kernel, reflection positivity is required after multiplication by every measurable half-path test for which the resulting product is integrable. Truncate common half-path prices before applying dominated convergence. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Magnetic
variable {F G:M.History→ℂ} {f:M.half.History→ℂ} {A:M.half.History→ℝ}

def tested (f:M.half.History→ℂ) (F:M.History→ℂ) (q:M.History) :=
  M.reflected f q * F q

def reflGood (F:M.History→ℂ) :=
  Measurable F ∧ ∀ f:M.half.History→ℂ,Measurable f→Integrable (M.tested f F) M.geometry→
    positive (∫ q,M.tested f F q ∂M.geometry)

theorem tested_m (m:Measurable f) (d:Measurable F) : Measurable (M.tested f F) :=
  (M.reflected_m m).mul d

theorem refl_local (m:Measurable F) (d:Measurable A)
    (u:∀ g:M.half.History→ℂ,Measurable g→∀ N:ℝ,(∀ x, ‖g x‖*A x≤N)→
      positive (∫ q,M.tested g F q ∂M.geometry)) : M.reflGood F := by
  refine ⟨m,fun f h i=>?_⟩
  let g (n:ℕ) (x:M.half.History):=if ‖f x‖*A x≤n then f x else 0
  have mg (n:ℕ):Measurable (g n):=
    Measurable.ite (measurableSet_le (h.norm.mul d) measurable_const) h measurable_const
  have b (n:ℕ) (x:M.half.History):‖g n x‖*A x≤n:=by
    unfold g
    split
    · assumption
    simp
  have k (n:ℕ) (q:M.History): ‖M.tested (g n) F q‖≤‖M.tested f F q‖:=by
    unfold tested reflected g
    split_ifs <;> simp <;> positivity
  have t (x:M.half.History): Tendsto (fun n=>g n x) atTop (𝓝 (f x)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖f x‖*A x))]
      with n a
    exact (if_pos a).symm
  apply positive_closure (l:=(atTop:Filter (ℕ))) (fun n=>u _ (mg n) n (b n))
  apply tendsto_integral_of_dominated_convergence (fun q=>‖M.tested f F q‖)
  · exact fun n=>(M.tested_m (mg n) m).aestronglyMeasurable
  · exact i.norm
  · exact fun n=>ae_of_all _ (k n)
  exact ae_of_all _ fun q=>((t (M.segment false q)).mul
    (Complex.continuous_conj.continuousAt.tendsto.comp (t (M.segment true q)))).mul
      tendsto_const_nhds

theorem refl_pure (m:Measurable f) : M.reflGood (M.reflected f) := by
  refine ⟨M.reflected_m m,fun g h i=>?_⟩
  have e:M.tested g (M.reflected f)=M.reflected (fun x=>g x*f x):=by
    funext q
    simp only [tested,reflected,map_mul]
    ring
  rw [e] at i ⊢
  exact M.reflected_positive (h.mul m) i

end Model

end UV.OpticalMoment

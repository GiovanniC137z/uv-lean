import UV.RelativisticFlightSeaSymbol

/-! Closure of reflection-positive kernels under multiplication by reflected squares, their finite sums and their locally dominated limits. This permits products of different charged rates coupled to the same normal trajectory. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
variable {F G:M.History→ℂ} {A B:M.half.History→ℝ}

def preserves (F:M.History→ℂ):=∀ {G:M.History→ℂ} {B:M.half.History→ℝ},
    M.reflGood G→M.halfPrice G B→M.reflGood (fun q=>F q*G q)

theorem one_price:M.halfPrice (fun _=>1) (fun _=>1):=
  ⟨measurable_const,fun _=>zero_le_one,fun _=>by simp⟩

theorem mul_price (a:M.halfPrice F A) (b:M.halfPrice G B):
    M.halfPrice (fun q=>F q*G q) (fun x=>A x*B x):=by
  refine ⟨a.1.mul b.1,fun x=>mul_nonneg (a.2.1 x) (b.2.1 x),fun q=>?_⟩
  rw [norm_mul,mul_mul_mul_comm]
  exact mul_le_mul (a.2.2 _) (b.2.2 _) (norm_nonneg _) (mul_nonneg (a.2.1 _) (a.2.1 _))

theorem pure_price {f:M.half.History→ℂ} (m:Measurable f):
    M.halfPrice (M.reflected f) (fun x=>‖f x‖):=
  ⟨m.norm,fun _=>norm_nonneg _,fun q=>by rw [reflected,norm_mul,Complex.norm_conj]⟩

theorem pure_preserves {f:M.half.History→ℂ} (m:Measurable f):M.preserves (M.reflected f):=by
  intro G B a _
  refine ⟨(M.reflected_m m).mul a.1,fun g u h=>?_⟩
  have e:M.tested g (fun q=>M.reflected f q*G q)=M.tested (fun x=>g x*f x) G:=by
    funext q
    simp only [tested,reflected,map_mul]
    ring
  rw [e] at h ⊢
  exact a.2 _ (u.mul m) h

theorem refl_one:M.reflGood (fun _=>1):=by
  have e:M.reflected (fun _=>1)=fun _=>1:=by funext; simp [reflected]
  rw [←e];exact M.refl_pure measurable_const

theorem preserves_good (a:M.preserves F):M.reflGood F:=by
  simpa only [mul_one] using a M.refl_one M.one_price

theorem preserves_sum {I:Type} (s:Finset I) (f:I→M.History→ℂ) (p:I→M.half.History→ℝ)
    (h:∀ i∈s,M.preserves (f i)) (r:∀ i∈s,M.halfPrice (f i) (p i)):
    M.preserves (fun q=>∑ i∈s,f i q):=by
  intro G B a b
  simp_rw [Finset.sum_mul]
  exact M.refl_sum _ (fun i q=>f i q*G q) (fun i x=>p i x*B x)
    (fun i u=>h i u a b) (fun i u=>M.mul_price (r i u) b)

theorem preserves_limit {I:Type} [Countable I] (f:Finset I→M.History→ℂ)
    (h:∀ i,M.preserves (f i)) (r:∀ i,M.halfPrice (f i) A)
    (l:∀ q,Tendsto (fun i=>f i q) atTop (𝓝 (F q))):M.preserves F:=by
  intro G B a b
  exact M.refl_limit (fun i q=>f i q*G q) (fun i=>h i a b)
    (fun i=>M.mul_price (r i) b) (fun q=>(l q).mul_const _)

end Model

end UV.OpticalMoment

import UV.ExchangeDepthLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! A signed sum will be taken after integrating the five positive chart laws. Keep the source separately from the electromagnetic cost. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

structure ChartLaw (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  w : Ω → ℝ
  y : Ω → ℝ
  l : Ω → ℝ
  mw : Measurable w
  my : Measurable y
  ml : Measurable l
  pw : ∀ q,0≤w q
  py : ∀ q,0≤y q

variable {Ω : Type} [MeasurableSpace Ω] (P : ChartLaw Ω)

def marksAt (j : ℕ) (q : Ω) := P.w q * P.l q ^ j
def bare (n j : ℕ) (q : Ω) := marksAt P j q * P.y q^n
def full : Prop := ∀ n j,Integrable (bare P n j) P.μ
def light : Prop := ∀ j,Integrable (marksAt P j) P.μ

theorem mark_meas (j : ℕ) : Measurable (marksAt P j) := P.mw.mul (P.ml.pow_const j)
theorem mark_nn {j : ℕ} (hj : Even j) (q : Ω) : 0≤marksAt P j q :=
  mul_nonneg (P.pw q) (hj.pow_nonneg _)
theorem full_light (h : full P) : light P := fun j => by
  have i := h 0 j
  unfold bare at i
  simpa using i

def realJet (j : ℕ) := lap P.μ (marksAt P j) P.y
def mass (n j : ℕ) := ∫ q,bare P n j q ∂P.μ
def absMass (n j : ℕ) := ∫⁻ q,ENNReal.ofReal (bare P n j q) ∂P.μ

theorem regular (h : full P) (n j : ℕ) :
    Tendsto (fun a => fd a (realJet P j) n 0) (𝓝[>] 0) (𝓝 (mass P n j)) :=
  fd_finite (full_light P h j) P.my P.py n (h n j)

theorem divergent (h : light P) (n : ℕ) {j : ℕ} (hj : Even j) (inf : absMass P n j=⊤) :
    Tendsto (fun a => fd a (realJet P j) n 0) (𝓝[>] 0) atTop :=
  fd_infinite (h j) (mark_nn P hj) P.my P.py n inf

def independent : ChartLaw (Ω×Ω) where
  μ := P.μ.prod P.μ
  w q := P.w q.1*P.w q.2
  y q := P.y q.1+P.y q.2
  l q := P.l q.1+P.l q.2
  mw := (P.mw.comp measurable_fst).mul (P.mw.comp measurable_snd)
  my := (P.my.comp measurable_fst).add (P.my.comp measurable_snd)
  ml := (P.ml.comp measurable_fst).add (P.ml.comp measurable_snd)
  pw _ := mul_nonneg (P.pw _) (P.pw _)
  py _ := add_nonneg (P.py _) (P.py _)

def splitMark (n j r s : ℕ) (z : Ω×Ω) :=
  (bare P r s z.1 * bare P (n-r) (j-s) z.2) * ((n.choose r : ℝ)*(j.choose s:ℝ))

theorem split_product (n j : ℕ) (z : Ω×Ω) :
    bare (independent P) n j z =
      ∑ r ∈ Finset.range (n+1),∑ s ∈ Finset.range (j+1),splitMark P n j r s z := by
  change (P.w z.1*P.w z.2)*(P.l z.1+P.l z.2)^j*(P.y z.1+P.y z.2)^n=_
  rw [add_pow,add_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold splitMark bare marksAt
  ring

theorem independent_full [SFinite P.μ] (hp : full P) : full (independent P) := by
  intro n j
  simp_rw [show bare (independent P) n j = fun z =>
    ∑ r ∈ Finset.range (n+1),∑ s ∈ Finset.range (j+1),splitMark P n j r s z from
    funext (split_product P n j)]
  exact integrable_finset_sum _ fun r _ => integrable_finset_sum _ fun s _ =>
    ((hp r s).mul_prod (hp (n-r) (j-s))).mul_const _

end UV.BandExchange

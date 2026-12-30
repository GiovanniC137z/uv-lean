import UV.MovingSeamMaxMark
import UV.MovingSeamMaxMinimum

/-! Statements on an arbitrary positive slab. Only the given charged eigenmode, the duration and the displayed integrands occur in the public conclusions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable {b ν d : ℝ} {N : ℕ}

/-- Internal specialization of path notation. None of the auxiliary optical
parameters enter the charged law, the marginal, or the maximal function. -/
def slabModel (ht : 0 < T) : Model false where
  E := Exponents.moving 0 (.inl rfl)
  m := 1
  g := 0
  T := T
  κ := 1
  a := 1
  δ := fun _ => 1
  d := 1
  hm := zero_lt_one
  ht := ht
  hk := zero_lt_one
  ha := zero_lt_one
  hd := zero_lt_one
  gap _ := le_rfl

def weightedMaximum (w : CWeight T) (φ : ℝ → ℝ) (p : RadialHistory T) :=
  width T (w.against (fun t => φ (p.val t)))

def instantMaximum (T b : ℝ) (p : RadialHistory T) :=
  height T (fun t => exp (-b*p.val t))

def fourierMaximum (T b ν : ℝ) (p : RadialHistory T) :=
  width T (transform ν (fun t => exp (-b*p.val t)))

theorem interval_maximal_slab (ht : 0 < T) (w : CWeight T) (hs : 2 ≤ s)
    (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x)
    (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1))
    (hi : Integrable (fun x => |σ x|^s) f.marginalLaw) :
    MemLp (weightedMaximum w φ) (ENNReal.ofReal s) (f.charged ht) ∧
    eLpNorm (weightedMaximum w φ) (ENNReal.ofReal s) (f.charged ht) ≤
      ENNReal.ofReal (CWeight.constant s * √T) *
        eLpNorm σ (ENNReal.ofReal s) f.marginalLaw :=
  w.maximal_inequality f (slabModel ht) hs d hc hi

theorem interval_maximal_extended (ht : 0 < T) (w : CWeight T) (hs : 2 ≤ s)
    (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x)
    (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1)) :
    eLpNorm (weightedMaximum w φ) (ENNReal.ofReal s) (f.charged ht) ≤
      ENNReal.ofReal (CWeight.constant s * √T) *
        eLpNorm σ (ENNReal.ofReal s) f.marginalLaw := by
  have hz : 0 < s := by linarith
  by_cases h : eLpNorm σ (ENNReal.ofReal s) f.marginalLaw = ⊤
  · have hC : 0 < CWeight.constant s :=
      Real.rpow_pos_of_pos (CWeight.coefficient_pos hs) _
    rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hC (sqrt_pos.2 ht))).ne']
    exact le_top
  have hm := hc.continuousOn.aestronglyMeasurable (μ:=f.marginalLaw) measurableSet_Ioo
  rw [Measure.restrict_eq_self_of_ae_mem (charged_interior f)] at hm
  have hp : MemLp σ (ENNReal.ofReal s) f.marginalLaw := ⟨hm, lt_top_iff_ne_top.mpr h⟩
  refine (interval_maximal_slab f ht w hs d hc ?_).2
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hz.le] using
    hp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top

theorem moving_mark_slab (ht : 0 < T) (hs : 2 ≤ s) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 ≤ b →
      (MemLp (instantMaximum T b) (ENNReal.ofReal s) (f.charged ht) ∧
        eLpNorm (instantMaximum T b) (ENNReal.ofReal s) (f.charged ht) ≤
          ENNReal.ofReal (C / (1+b)^N)) ∧
      ∀ ν : ℝ, MemLp (fourierMaximum T b ν) (ENNReal.ofReal s) (f.charged ht) ∧
        eLpNorm (fourierMaximum T b ν) (ENNReal.ofReal s) (f.charged ht) ≤
          ENNReal.ofReal (C / ((1+|ν|)*(1+b)^N)) :=
  moving_mark f (slabModel ht) hs N

theorem inverse_supremum_slab (ht : 0 < T) (hd : 0 < d) (hs : 0 < s) :
    Integrable (fun p : RadialHistory T =>
      (sSup ((fun t => (p.val t)^(-d)) '' Icc (0:ℝ) T))^s) (f.charged ht) :=
  inverse_supremum f (slabModel ht) hd hs

end UV.MovingChargedDepth.Maximal

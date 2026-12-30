import UV.MovingSeamMaxDeterministic

/-! The left grid point at an arbitrary time in the slab, with an explicit mesh-size error and the correct value at the right endpoint. -/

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

def indexAt (T : ℝ) (m : ℕ) (t : ℝ) := ⌊t / tick T m⌋₊

theorem index_le (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (m : ℕ) :
    indexAt T m t ≤ 2^m := by
  have h := tick_pos hT m
  have hh := (Nat.floor_le (div_nonneg ht.1 h.le)).trans
    ((div_le_iff₀ h).mpr (ht.2.trans_eq (tick_count m).symm))
  exact_mod_cast hh

theorem reaches (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Tendsto (fun m => stamp T m false (indexAt T m t)) atTop (𝓝 t) := by
  have he (m : ℕ) : stamp T m false (indexAt T m t) ≤ t := by
    rw [←stamp_count]
    exact (le_div_iff₀ (tick_pos hT _)).mp (Nat.floor_le (div_nonneg ht.1 (tick_pos hT _).le))
  have hl (m : ℕ) : t - tick T m ≤ stamp T m false (indexAt T m t) := by
    rw [←stamp_count,sub_le_iff_le_add]
    have h := (div_lt_iff₀ (tick_pos hT m)).mp (Nat.lt_floor_add_one (t/tick T m))
    rw [add_mul,one_mul] at h
    exact h.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (UV.OpticalMoment.tick_zero T).const_sub t) tendsto_const_nhds hl he

end UV.MovingChargedDepth.Maximal

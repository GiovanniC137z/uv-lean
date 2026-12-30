import UV.MovingSeamMaxGrid

/-! Forward and reversed dyadic observations of the charged radial paths. Index zero in the history is the current radius. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping UV.OpticalMoment.Model UV.OpticalMoment.Product
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}

def stamp (T : ℝ) (m : ℕ) (b : Bool) (i : ℕ) :=
  if b then T - T * i / 2^m else T*i / 2^m

theorem stamp_mem (ht : 0 < T) (m : ℕ) (b : Bool) {i : ℕ} (hi : i ≤ 2^m) :
    stamp T m b i ∈ Icc 0 T := by
  have hlo : 0 ≤ T*i/2^m := by positivity
  have hhi : T*i/2^m ≤ T :=
    (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) ht.le)
  unfold stamp
  split_ifs <;> constructor <;> linarith

def observeGrid (m : ℕ) (b : Bool) : Grid M.Path where
  N := 2^m
  seq i p l := p.val (stamp M.T m b (i-l))
  m i := measurable_pi_lambda _ (fun _ => observe _)
  shift i _ p := by
    funext k
    simp only [past,Nat.succ_sub_succ_eq_sub]

theorem sample (m : ℕ) (b : Bool) (i : ℕ) (p : M.Path) :
    (observeGrid M m b).atTime i p = p.val (stamp M.T m b i) := by
  simp [Grid.atTime,observeGrid]

theorem sample_marginal (m : ℕ) (b : Bool) {i : ℕ} (hi : i ≤ 2^m) :
    (f.charged M.ht).map ((observeGrid M m b).atTime i) = f.marginalLaw := by
  simp_rw [funext (sample M m b i)]
  exact M.stationary_marginal f (stamp_mem M.ht m b hi)

theorem sample_left (m : ℕ) (b : Bool) (p : M.Path) {i : ℕ} (hi : i ≤ 2^m) :
    (observeGrid M (m+1) b).atTime i p =
      (observeGrid M.half m false).atTime i (M.cut b p) := by
  rw [sample,sample,M.cut_val b _ (stamp_mem M.half.ht m false hi)]
  congr 1
  have hh : M.half.T = M.T/2 := rfl
  cases b <;> simp [stamp,hh,pow_succ] <;> ring

theorem sample_right (m : ℕ) (b : Bool) (p : M.Path) {i : ℕ} (hi : i ≤ 2^m) :
    (observeGrid M (m+1) b).atTime (2^m+i) p =
      (observeGrid M.half m true).atTime i (M.cut (!b) p) := by
  rw [sample,sample,M.cut_val (!b) _ (stamp_mem M.half.ht m true hi)]
  congr 1
  have hh : M.half.T = M.T/2 := rfl
  cases b <;> simp [stamp,hh,pow_succ] <;> field_simp <;> ring

end UV.MovingChargedDepth.Maximal

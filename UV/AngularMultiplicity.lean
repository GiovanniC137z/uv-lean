import UV.AngularWeightBound

/-! A fixed positive minimum can arise from at most two translations
per interval. We count even when several shifts coincide. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {n : ℕ}

def signed (f : ℕ → ℝ≥0∞) : ℤ → ℝ≥0∞
  | .ofNat 0 => 0
  | .ofNat (k+1) => f k
  | .negSucc k => f k

theorem signed_hit (f : ℕ → ℝ≥0∞) {j : ℤ} {k : ℕ} (h : j.natAbs = k+1) :
    signed f j = f k := by
  cases j with
  | ofNat l =>
    change l = k+1 at h
    subst l
    rfl
  | negSucc l =>
    change l+1 = k+1 at h
    rw [Nat.succ.inj h]
    rfl

theorem signed_sum (f : ℕ → ℝ≥0∞) (a : ℤ) :
    ∑' j, signed f (j+a) = 2 * ∑' k,f k := by
  change ∑' j,signed f (Equiv.addRight a j) = _
  rw [Equiv.tsum_eq,←Equiv.intEquivNatSumNat.symm.tsum_eq (signed f)]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑' m : ℕ, signed f (.ofNat m)) + (∑' m : ℕ,f m) = _
  rw [tsum_eq_zero_add' (f:=fun m : ℕ => signed f (.ofNat m)) ENNReal.summable]
  change 0 + (∑' m : ℕ,f m) + _ = _
  rw [zero_add,two_mul]

theorem count_shifts (f : ℕ → ℝ≥0∞) (s : Fin (n+1) → ℤ) :
    (∑' j : ℤ, ∑ i,signed f (j+s i)) = ((n+1:ℕ):ℝ≥0∞) * (2 * ∑' k,f k) := by
  have e (j : ℤ) : (∑ i,signed f (j+s i)) = ∑' i,signed f (j+s i) :=
    (tsum_fintype (fun i => signed f (j+s i))).symm
  simp_rw [e]
  rw [ENNReal.tsum_comm,tsum_fintype]
  simp_rw [signed_sum]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def contribution (S : NormalWordSpectra) (p : Fin (n+1) → ℝ)
    (s : Fin (n+1) → ℤ) (u : Fin (n+1) → ℝ) (j : ℤ) : ℝ≥0∞ :=
  if ∀ i, j+s i≠0 then ∫⁻ z, radialHeatWordIntegrand S p (fun i => j+s i) u z ∂cube (n+1)
  else 0

def allCharged (S : NormalWordSpectra) (p : Fin (n+1) → ℝ)
    (s : Fin (n+1) → ℤ) (u : Fin (n+1) → ℝ) : ℝ≥0∞ := ∑' j, contribution S p s u j

def upperFactor (n : ℕ) := ((n+1:ℕ):ℝ≥0∞) * ((n+1:ℕ):ℝ≥0∞) * 2

theorem reduce (S : NormalWordSpectra) {p u : Fin (n+1) → ℝ} (s : Fin (n+1) → ℤ)
    (hp : ∀ i,0≤p i) (hu : ∀ i,0<u i) :
    allCharged S p s u ≤ upperFactor n * ∑' k,marked S (∑ i,p i) (∑ i,u i) k := by
  let f := marked S (∑ i,p i) (∑ i,u i)
  calc
    _ ≤ ∑' j : ℤ, ((n+1:ℕ):ℝ≥0∞) * ∑ i,signed f (j+s i) := by
      apply ENNReal.tsum_le_tsum
      intro j
      unfold contribution
      split
      next he =>
        obtain ⟨i,hi,hmin⟩ := Finset.univ.exists_min_image (fun i => |j+s i|) Finset.univ_nonempty
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr (he i))
        refine le_trans ?_ (mul_le_mul' le_rfl (Finset.single_le_sum (fun _ _ => zero_le _) hi))
        rw [signed_hit f hk]
        apply mixed_to_single S hp hu
        intro a
        have hh := hmin a (Finset.mem_univ _)
        rw [←Int.natCast_natAbs (j+s i),hk,Nat.cast_succ] at hh
        exact hh
      next => exact zero_le _
    _ = _ := by rw [ENNReal.tsum_mul_left,count_shifts];simp only [upperFactor,mul_assoc,f]

end UV.AngularWord

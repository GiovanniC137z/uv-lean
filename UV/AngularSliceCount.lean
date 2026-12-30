import UV.AngularWedge
import UV.AngularSlices

/-! Counting shifted positive sectors inside the annulus and comparing
with one deliberately larger angular potential. -/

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

variable {n m : ℕ}

theorem positive_shifts {s : Fin (n+1) → ℤ} (hm : ∀ i, |s i| ≤ m)
    {N : ℕ} (hmN : 2*m≤N) (k : ℕ) (hk : k<N) :
    (∀ i,(m:ℤ)+k+1+s i≠0) ∧ ∀ i,|(m:ℤ)+k+1+s i| ≤ |(2:ℤ)*N| := by
  have h (i) := abs_le.mp (hm i)
  constructor
  · intro i
    have := h i
    omega
  intro i
  have := h i
  rw [abs_of_pos (by omega : (0:ℤ)<m+k+1+s i),abs_of_pos (by omega)]
  omega

theorem many_slices (S : NormalWordSpectra) {p u : Fin (n+1) → ℝ}
    {s : Fin (n+1) → ℤ} (hm : ∀ i, |s i| ≤ m) (hp : ∀ i,0≤p i) (hu : ∀ i,0<u i)
    {a x : ℝ} (ha : a∈R) (he : ∑ i,u i=a^8) (hx : x∈Ioc (stretch n m*a) (1/2)) :
    ENNReal.ofReal (width x (a^8)/2) * ENNReal.ofReal (floorAt (∑ i,p i) (a^8) x) ≤
      ∑' j,slice S p s u j x := by
  obtain ⟨hc,hw⟩ := wedge ha hx.1.le
  let N := ⌊width x (a^8)⌋₊
  obtain ⟨hmN,hN0,hN1⟩ := floor_width hw
  have hnm : m<N := hmN
  have htN : 2*m≤N := Nat.le_floor (by push_cast;linarith)
  have hk : (2:ℤ)*N≠0 := by omega
  let J : AngularCharge := ⟨(2:ℤ)*N,hk⟩
  have ht := pow_pos ha.1 8
  have hx0 := (mul_pos (zero_lt_one.trans_le (stretch_ge n m)) ha.1).trans hx.1
  have hc1 : 512*(n:ℝ)*a^8≤x^2 := by nlinarith
  have hL : a^8*loss J x≤1/4 :=
    loss_budget hx0 ht (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
      (by dsimp [J];positivity) (by dsimp [J]; push_cast; exact mul_le_mul_of_nonneg_left hN1 (by norm_num))
  obtain ⟨b,hb⟩ := from_spectra S hk
  have hr := return_lower b hp hu ⟨hx0,hx.2⟩ he hL hc1
  let f : ℕ → ℤ := fun k => (m:ℤ)+k+1
  have hf : Function.Injective f := by intro i j; dsimp [f];omega
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective hf (fun j => slice S p s u j x))
  apply le_trans _ (ENNReal.sum_le_tsum (Finset.range N))
  refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hN0) le_rfl) ?_
  have eq (v : ℝ≥0∞) : (N:ℝ≥0∞)*v = ∑ _i ∈ Finset.range N,v := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [ENNReal.ofReal_natCast]
  refine le_trans (eq _).le ?_
  apply Finset.sum_le_sum
  intro k hk'
  obtain ⟨h1,h2⟩ := positive_shifts hm htN k (Finset.mem_range.mp hk')
  exact hr.trans (slice_floor S s hk b hb h1 h2 hu ⟨hx0,by linarith [hx.2]⟩)

end UV.AngularWord

import UV.AngularReturn

/-! A radial annulus carrying at least x⁴/(256√t) initial sectors. -/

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

def width (x t : ℝ) := x^4/(128*√t)

def stretch (n m : ℕ) : ℝ := 512*(n+m+1 : ℕ)

theorem stretch_ge (n m : ℕ) : 1 ≤ stretch n m := by
  unfold stretch
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]

theorem wedge {n m : ℕ} {a x : ℝ} (ha : a∈R) (hx : stretch n m*a ≤ x) :
    512*((n:ℝ)+1)*a^8≤x^2 ∧ 2*((m:ℝ)+1)≤width x (a^8) := by
  let L := stretch n m
  have hL : 1≤L := stretch_ge _ _
  have hn : 512*((n:ℝ)+1)≤L := by unfold L stretch;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hm : 256*((m:ℝ)+1)≤L := by
    unfold L stretch
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have h8 : a^8 ≤ a^2 := pow_le_pow_of_le_one ha.1.le ha.2 (by decide)
  have hp := zero_lt_one.trans_le hL
  have ha0 := ha.1
  constructor
  · have h2 : L ≤ L^2 := by nlinarith
    refine le_trans ?_ (pow_le_pow_left₀ (mul_pos hp ha0).le hx 2)
    rw [mul_pow]
    exact mul_le_mul (hn.trans h2) h8 (by positivity) (by positivity)
  have h4 : L ≤ L^4 := by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1≤4 by decide)
  rw [width,show a^8=(a^4)^2 by ring, sqrt_sq (by positivity),le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (mul_pos hp ha0).le hx 4)
  rw [mul_pow,show 2*((m:ℝ)+1)*(128*a^4)=256*((m:ℝ)+1)*a^4 by ring]
  exact mul_le_mul_of_nonneg_right (hm.trans h4) (by positivity)

theorem floor_width {m : ℕ} {y : ℝ} (h : 2*((m:ℝ)+1)≤y) :
    m<⌊y⌋₊ ∧ y/2≤(⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ) ≤ y := by
  have he := Nat.lt_floor_add_one y
  refine ⟨?_,by linarith [Nat.cast_nonneg (α:=ℝ) m],Nat.floor_le (by linarith [Nat.cast_nonneg (α:=ℝ) m])⟩
  exact_mod_cast (show (m:ℝ)<(⌊y⌋₊:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) m])

theorem loss_budget {x t : ℝ} (hx : 0<x) (ht : 0<t)
    (hl : 512*t≤x^2) {J : AngularCharge} (hj : 0≤((J:ℤ):ℝ)) (hm : ((J:ℤ):ℝ)≤2*width x t) :
    t*loss J x ≤ 1/4 := by
  have h1 : t*(16/x^2)≤1/32 := by field_simp; linarith
  have h2 : t*(256*((J:ℤ):ℝ)^2/x^8) ≤ 1/16 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hj hm 2) (show (0:ℝ)≤256 by norm_num)) (by positivity)) ht.le)
    rw [width,mul_pow,div_pow,mul_pow (128:ℝ),sq_sqrt ht.le]
    exact le_of_eq (by field_simp;ring)
  rw [loss,mul_add]
  linarith

end UV.AngularWord

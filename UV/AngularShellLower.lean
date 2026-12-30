import UV.AngularShell

/-! A fixed subannulus suffices below the threshold. Above it, shrink
the subannulus with time. At the threshold use its full logarithmic width. -/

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

def radius (L : ℝ) := min (1/(4*L)) (exp (-1-2*log (2*L)))

theorem radius_pos {L : ℝ} (hL : 0<L) : 0<radius L := by
  unfold radius
  positivity

theorem shell_sub {L a : ℝ} (ha : 0<a) (hL : 0<L) (hs : a≤radius L) :
    0<L*a ∧ L*a ≤ 1/4 := by
  have h := (le_div_iff₀ (by positivity : 0<4*L)).mp (le_min_iff.mp hs).1
  exact ⟨mul_pos hL ha,by linarith⟩

theorem critical_shell {L a : ℝ} (ha : a∈R) (hL : 0<L) (hs : a≤radius L) :
    (1+|log (a^8)|)/16 ≤ log ((1/2)/(L*a)) := by
  have h := log_le_log ha.1 (le_min_iff.mp hs).2
  have h0 := log_nonpos ha.1.le ha.2
  rw [log_exp] at h
  rw [log_pow,show (1:ℝ)/2/(L*a) = 1/(2*L*a) by ring,one_div,log_inv,log_mul
    (mul_pos (by norm_num) hL).ne' ha.1.ne']
  push_cast
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem shell_floor {L : ℝ} (hL : 0<L) (P : ℝ) :
    ∃ c : ℝ, 0<c ∧ ∀ a∈R, a≤radius L →
      ENNReal.ofReal (c*face P a) ≤ shell P (L*a) (1/2) := by
  rcases lt_trichotomy P 5 with he|he|he
  · have hn := sub_pos.mpr he
    let c := ((1/2:ℝ)^(5-P)-(1/4:ℝ)^(5-P))/(5-P)
    have hc : 0<c := div_pos (sub_pos.mpr
      (rpow_lt_rpow (by norm_num) (by norm_num) hn)) hn
    refine ⟨c,hc,fun a ha hs => ?_⟩
    have hl := (shell_sub ha.1 hL hs).2
    refine le_trans ?_ (show shell P (1/4) (1/2) ≤ shell P (L*a) (1/2) from
      lintegral_mono_set (Ioc_subset_Ioc hl le_rfl))
    rw [shell_eq (by norm_num) (by norm_num),if_neg he.ne,face,if_pos he,mul_one]
  · subst P
    refine ⟨1/16,by norm_num,fun a ha hs => ?_⟩
    obtain ⟨hl,hu⟩ := shell_sub ha.1 hL hs
    rw [shell_eq hl (by linarith)]
    simp only [face,if_neg (lt_irrefl _), if_true]
    rw [one_div (16:ℝ),inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (critical_shell ha hL hs)
  have hn := sub_neg.mpr he
  let c := ((2*L)^(5-P)-L^(5-P))/(5-P)
  have hc : 0<c := div_pos_of_neg_of_neg
    (sub_neg.mpr (rpow_lt_rpow_of_neg hL (by linarith) hn)) hn
  refine ⟨c,hc,fun a ha hs => ?_⟩
  obtain ⟨hl,hu⟩ := shell_sub ha.1 hL hs
  have hle : (2*L)*a ≤ 1/2 := by linarith
  refine le_trans ?_ (show shell P (L*a) (2*L*a) ≤ shell P (L*a) (1/2) from
    lintegral_mono_set (Ioc_subset_Ioc le_rfl hle))
  rw [shell_eq hl (by linarith)]
  simp only [face,if_neg he.ne',if_neg he.not_gt,mul_rpow hL.le ha.1.le,
    mul_rpow (show 0≤2*L by positivity) ha.1.le]
  apply ENNReal.ofReal_le_ofReal
  unfold c
  exact le_of_eq (by ring)

end UV.AngularWord

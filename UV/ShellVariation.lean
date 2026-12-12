import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A one-dimensional positive test matrix on the normalized transverse
interval (K = 2). Every fixed label has a constant source germ at zero.
The averaged second variation still detects a shrinking layer. -/
noncomputable section
namespace UV.ShellVariation
open MeasureTheory Real Set Filter
open scoped Topology

def bump (u : ℝ) := (max u 0 * max (1-u) 0)^3
def H (x z : ℝ) := 1 + bump (|x|/z^2)
def mean (f : ℝ → ℝ) := (∫ x in (-1:ℝ)..1, f x)/2
def gap (z : ℝ) := log (mean fun x => H x z) - mean (fun x => log (H x z))

theorem bump_pos (u : ℝ) : 0 ≤ bump u := by unfold bump; positivity
theorem positive (x z : ℝ) : 0 < H x z := add_pos_of_pos_of_nonneg one_pos (bump_pos _)
theorem initial (x : ℝ) : H x 0 = 1 := by simp [H,bump]

theorem germ (x : ℝ) : H x =ᶠ[𝓝 0] fun _ => 1 := by
  by_cases hx : x = 0
  · filter_upwards with z
    simp [hx,H,bump]
  have he : ∀ᶠ z : ℝ in 𝓝 0, z^2 < |x| :=
    (show Continuous (fun z : ℝ => z^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using abs_pos.mpr hx : (0:ℝ)^2 < |x|))
  filter_upwards [he] with z hz
  by_cases h : z = 0
  · simp [h,initial]
  have h0 : 1-|x|/z^2 ≤ 0 := sub_nonpos.mpr ((one_le_div (by positivity : 0 < z^2)).mpr hz.le)
  simp [H,bump,max_eq_right h0]

theorem pointwise (x : ℝ) : deriv (H x) 0 = 0 ∧ deriv (deriv (H x)) 0 = 0 := by
  rw [(germ x).deriv_eq,(germ x).deriv.deriv_eq]
  simp

theorem symmetric (f : ℝ → ℝ) (hf : Continuous f) :
    mean (fun x => f |x|) = ∫ x in (0:ℝ)..1, f x := by
  have hc : Continuous (fun x => f |x|) := by fun_prop
  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=1) (fun x => f |x|)
  simp only [abs_neg,neg_zero] at he
  rw [mean,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1),← he,add_self_div_two]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp [abs_of_nonneg hx.1]

theorem layer {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (h1 : ∀ x ≥ 1, f x = 0) {z : ℝ} (hz : z^2 ≤ 1) :
    mean (fun x => f (|x|/z^2)) = z^2 * ∫ x in (0:ℝ)..1, f x := by
  rw [symmetric (fun x => f (x/z^2)) (by fun_prop)]
  by_cases h : z = 0
  · simp [h,h0]
  have h2 : 0 < z^2 := by positivity
  rw [intervalIntegral.integral_comp_div f h2.ne',zero_div,smul_eq_mul]
  have h3 : 1 ≤ 1/z^2 := (one_le_div h2).mpr hz
  have ht : (∫ x in (1:ℝ)..(1/z^2), f x) = 0 := by
    rw [← intervalIntegral.integral_zero (μ:=volume) (E:=ℝ) (a:=1) (b:=1/z^2)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h3] at hx
    exact h1 x hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 1)
    (hf.intervalIntegrable 1 (1/z^2)),ht,add_zero]


def A := ∫ x in (0:ℝ)..1, bump x
def B := ∫ x in (0:ℝ)..1, log (1+bump x)

theorem bump_cont : Continuous bump := by unfold bump; fun_prop
theorem log_cont : Continuous (fun x => log (1+bump x)) :=
  (continuous_const.add bump_cont).log (fun x => ne_of_gt (by linarith [bump_pos x]))

theorem strict : B < A := by
  rw [← sub_pos,A,B,← intervalIntegral.integral_sub
    (bump_cont.intervalIntegrable _ _) (log_cont.intervalIntegrable _ _)]
  apply intervalIntegral.integral_pos zero_lt_one (bump_cont.sub log_cont).continuousOn
  · intro x _
    exact sub_nonneg.mpr (by
      have hh := log_le_sub_one_of_pos (show 0 < 1+bump x by linarith [bump_pos x])
      linarith)
  refine ⟨1/2,by constructor <;> norm_num,?_⟩
  have h : 0 < bump (1/2) := by norm_num [bump]
  have hh := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1+bump (1/2)) (by linarith)
  linarith

theorem gap_near : gap =ᶠ[𝓝 0] fun z => log (1+z^2*A)-z^2*B := by
  have he : ∀ᶠ z : ℝ in 𝓝 0, z^2 < 1 :=
    (show Continuous (fun z : ℝ => z^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)^2 < 1))
  filter_upwards [he] with z hz
  have ht (u : ℝ) (hu : 1 ≤ u) : bump u = 0 := by
    simp [bump,max_eq_right (sub_nonpos.mpr hu)]
  have hA := layer bump_cont (by simp [bump]) ht hz.le
  have hB := layer log_cont (by simp [bump]) (fun u hu => by simp [ht u hu]) hz.le
  have ha : mean (fun x => H x z) = 1+z^2*A := by
    rw [A,← hA]
    unfold mean H
    dsimp only
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by unfold bump; fun_prop : Continuous (fun x : ℝ => bump (|x|/z^2))).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [gap,ha,B,← hB]
  rfl

theorem gap_second : deriv (deriv gap) 0 = 2*(A-B) := by
  let f (z : ℝ) := 1+z^2*A
  have hd (z : ℝ) : HasDerivAt f (2*z*A) z := by
    simpa [f] using (((hasDerivAt_id' z).pow 2).mul_const A).const_add 1
  have hf : f 0 = 1 := by simp [f]
  have hg : deriv gap =ᶠ[𝓝 0] fun z => (2*z*A)/f z - 2*z*B := by
    apply gap_near.deriv.trans
    filter_upwards [(hd 0).continuousAt.eventually_ne (by simp [hf] : f 0 ≠ 0)] with z hz
    have db : HasDerivAt (fun u => u^2*B) (2*z*B) z := by
      simpa using ((hasDerivAt_id' z).pow 2).mul_const B
    exact (((hd z).log hz).sub db).deriv
  have dn (c : ℝ) := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const c)
  rw [hg.deriv_eq]
  refine (((dn A).div (hd 0) (by simp [hf])).sub (dn B)).deriv.trans ?_
  rw [hf]
  ring

theorem gap_derivative : HasDerivAt (deriv gap) (2*(A-B)) 0 := by
  rw [← gap_second]
  apply DifferentiableAt.hasDerivAt
  by_contra h
  have hh := deriv_zero_of_not_differentiableAt h
  rw [gap_second] at hh
  linarith [strict]

theorem variance_failure :
    mean (fun x => (deriv (H x) 0 - mean (fun y => deriv (H y) 0))^2) <
      deriv (deriv gap) 0 := by
  simp only [fun x => (pointwise x).1,mean,intervalIntegral.integral_zero,zero_div,
    sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,gap_second]
  linarith [strict]

end UV.ShellVariation

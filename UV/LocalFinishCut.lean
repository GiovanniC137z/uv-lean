import UV.LocalFinishExit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Weighted cut identities at the scalar density stage. Identifying
the input mass derivative with a given analytic discontinuity is a
separate step. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real Filter
open scoped Topology

theorem threshold (b db c dc : ℝ → ℝ) {U : ℝ} (hu : 0<U)
    (hb : ContinuousOn b (Icc 0 U)) (hc : ContinuousOn c (Icc 0 U))
    (eb : ∀ x ∈ Ioo 0 U, HasDerivAt b (db x) x)
    (ec : ∀ x ∈ Ioo 0 U, HasDerivAt c (dc x) x)
    (ib : IntervalIntegrable db volume 0 U) (ic : IntervalIntegrable dc volume 0 U)
    (b0 : b 0=1) (cu : c U=0) :
    (∫ v in (0:ℝ)..U,b v*(-dc v)) = c 0+∫ v in (0:ℝ)..U, db v*c v := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=U) (u:=b) (v:=c) (by rwa [uIcc_of_le hu.le]) (by rwa [uIcc_of_le hu.le])
    (by rwa [min_eq_left hu.le,max_eq_right hu.le])
    (by rwa [min_eq_left hu.le,max_eq_right hu.le]) ib ic
  simp_rw [mul_neg,intervalIntegral.integral_neg,h,b0,cu]; ring

def sphereWeight (a v : ℝ) := if v≤a then (1:ℝ) else a^2/v^2

theorem sphere_cut (c dc : ℝ → ℝ) {U a : ℝ} (hu : 0<U) (ha : 0<a)
    (hc : ContinuousOn c (Icc 0 U))
    (ec : ∀ x ∈ Ioo 0 U, HasDerivAt c (dc x) x)
    (ic : IntervalIntegrable dc volume 0 U) (cu : c U=0) :
    (∫ v in (0:ℝ)..U,sphereWeight a v*(-dc v)) =
      c 0 - if a<U then ∫ v in a..U,2*a^2/v^3*c v else 0 := by
  have base (b : ℝ) (hb : 0≤b) (bu : b≤U) :
      (∫ v in (0:ℝ)..b,sphereWeight a v*(-dc v)) = c 0-c b ∨ a<b := by
    by_cases hh : a<b
    · exact .inr hh
    left
    have sub : Icc 0 b ⊆ Icc 0 U := Icc_subset_Icc_right bu
    have hi : IntervalIntegrable dc volume 0 b := ic.mono_set
      (by rw [uIcc_of_le hb,uIcc_of_le hu.le];exact sub)
    have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb (hc.mono sub)
      (fun v hv => ec v ⟨hv.1,hv.2.trans_le bu⟩) hi
    trans ∫ v in (0:ℝ)..b,-dc v
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb]
      intro v h
      simp [sphereWeight,h.2.trans (le_of_not_gt hh)]
    rw [intervalIntegral.integral_neg,hv];ring
  split_ifs with h
  · have sub : Icc a U ⊆ Icc 0 U := Icc_subset_Icc_left ha.le
    let q := fun v : ℝ => a^2/v^2
    let dq := fun v : ℝ => -(2*a^2/v^3)
    have eq : ContinuousOn q (Icc a U) := continuousOn_const.div
      (continuousOn_id.pow 2) (fun v hv => pow_ne_zero _ (ha.trans_le hv.1).ne')
    have ed : ContinuousOn dq (Icc a U) := (continuousOn_const.div
      (continuousOn_id.pow 3) (fun v hv => pow_ne_zero _ (ha.trans_le hv.1).ne')).neg
    have deriv (v) (hv : v∈Ioo a U) : HasDerivAt q (dq v) v := by
      have hv' := ha.trans hv.1
      unfold q dq
      convert (hasDerivAt_const v (a^2)).div ((hasDerivAt_id' v).pow 2)
        (by change v^2≠0; positivity) using 1
      simp only [Pi.pow_apply]
      field_simp;ring
    have iq : IntervalIntegrable dq volume a U :=
      ed.intervalIntegrable_of_Icc h.le
    have iu : IntervalIntegrable dc volume a U := ic.mono_set
      (by rw [uIcc_of_le h.le,uIcc_of_le hu.le];exact sub)
    have hq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a:=a) (b:=U) (u:=q) (v:=c) (by rwa [uIcc_of_le h.le])
      (by rw [uIcc_of_le h.le]; exact hc.mono sub)
      (by rwa [min_eq_left h.le,max_eq_right h.le])
      (by rw [min_eq_left h.le,max_eq_right h.le];exact fun v hv => ec v ⟨ha.trans hv.1,hv.2⟩)
      iq iu
    have qa : q a=1 := div_self (by positivity)
    rw [qa,cu] at hq
    have he (v) (hv : v∈Icc a U) : sphereWeight a v=q v := by
      rcases eq_or_lt_of_le hv.1 with e|e
      · subst v; simp [sphereWeight,qa]
      simp [sphereWeight,q,not_le.mpr e]
    have i0 : IntervalIntegrable dc volume 0 a := ic.mono_set
      (by rw [uIcc_of_le ha.le,uIcc_of_le hu.le];exact Icc_subset_Icc_right h.le)
    have h0 : ContinuousOn (sphereWeight a) (uIcc 0 a) := by
      rw [uIcc_of_le ha.le]
      exact (continuousOn_const (c:=(1:ℝ))).congr (fun v hv => by simp [sphereWeight,hv.2])
    have h1 : ContinuousOn (sphereWeight a) (uIcc a U) := by
      rw [uIcc_of_le h.le]; exact eq.congr he
    rw [←intervalIntegral.integral_add_adjacent_intervals (f:=fun v => sphereWeight a v*(-dc v)) (i0.neg.continuousOn_mul h0)
      (iu.neg.continuousOn_mul h1),(base a ha.le h.le).resolve_right (lt_irrefl _)]
    have e : (∫ v in a..U,sphereWeight a v*(-dc v))=∫ v in a..U,-(q v*dc v) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h.le]
      intro v hv; simp [he v hv]
    rw [e,intervalIntegral.integral_neg,hq]
    unfold dq
    simp_rw [neg_mul,intervalIntegral.integral_neg]
    ring
  rw [(base U hu.le le_rfl).resolve_right h,cu]

end UV.LocalLaws

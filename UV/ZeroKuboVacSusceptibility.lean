import UV.ZeroKuboVacRemove
import UV.ZeroKuboClosure

/-! Comparison at full resolution on every test of finite free variance. Normalize by the positive vacuum amplitude and keep the subtraction of the one-point function in both inequalities. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a C : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (hC : 0≤C) (hb : (∑' k,price m σ g R k)≤C)
    (L q : ℝ)

def measured (hr : 0<R) (ha : 0<a) (m σ g L q : ℝ) (u : Sample) :=
  variance (white Key) (matter hr ha m σ g L q) (isonormal canonical u)
def standard (u : Sample) := ∑' i,u i ^ 2

include hs hg hR
theorem matter_meas : Measurable (matter hr ha m σ g L q) :=
  (view_meas (exact_meas hr ha) hs hg hR L q).exp

theorem dominated (x : Sample) :
    ‖matter hr ha m σ g L q x‖ ≤ exp (radius m σ g R L) := by
  rw [matter,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr ((le_abs_self _).trans (view_bound (exact_meas hr ha) hs hg hR L q x))

theorem amplitude : 0 < ∫ x,matter hr ha m σ g L q x ∂white Key :=
  integral_exp_pos (f:=view (actual hr ha) m σ g R L q)
    ((integrable_const _).mono' (matter_meas hr ha hs hg hR L q).aestronglyMeasurable
      (ae_of_all _ (dominated hr ha hs hg hR L q)))

theorem projected_meas (a : ℝ) (n : ℕ) :
    Measurable (weightProj hr m σ g a L q n) := by
  have h := (view_meas (limited_good hr a n) hs hg hR L q).exp
  simp_rw [restore] at h
  exact h

theorem projected_dom (a : ℝ) (n : ℕ) (x : Sample) :
    ‖weightProj hr m σ g a L q n x‖ ≤ exp (radius m σ g R L) := by
  rw [weightProj,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr ((le_abs_self _).trans
    (projected_bound hr hs hg hR L q (cut (panels n) x) a))

include hC hb
theorem fixed (u : Sample) (s : Finset Key) :
    Between (52192*C*q^2) (SlabPhoton.cost s u)
      (variance (white Key) (matter hr ha m σ g L q) (cylinder s u)) := by
  obtain ⟨r,h₁,h₂⟩ := weight_limit_ae hr ha hs hg hR L q
  apply cut_test canonical
    (fun i => (projected_meas hr hs hg hR L q a (r i)).aestronglyMeasurable)
    (fun i => ae_of_all _ (projected_dom hr hs hg hR L q a (r i)))
    (amplitude hr ha hs hg hR L q).ne' h₂ s u
  filter_upwards [(trunc_limit.comp h₁).eventually (eventually_ge_atTop s)] with i hi
  exact gaussian_cut hr ha hs hg hR hC hb L q u s (r i) hi

theorem exact_between (u : Sample) (hu : Summable fun i => u i ^ 2) :
    Between (52192*C*q^2) (standard u) (measured hr ha m σ g L q u) :=
  comparison_closure canonical (matter_meas hr ha hs hg hR L q).aestronglyMeasurable
    (ae_of_all _ (dominated hr ha hs hg hR L q)) hu (fixed hr ha hs hg hR hC hb L q u)

end UV.SlabPhoton.Vacuum

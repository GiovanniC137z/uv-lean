import UV.PairDiracRepairIntegral

/-! The mixed Green resolvent identity on the full time square, including coincident vertices, without an operator-norm power series in the hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p r : Fibre) {T t s : ℝ}

theorem resolvent_identity (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    IntervalIntegrable (insertion p r T t s) volume 0 T ∧
    (∫ u in (0:ℝ)..T,insertion p r T t s u) = green r T t s - green p T t s := by
  have hT := ht.1.trans ht.2
  by_cases h : s ≤ t
  · obtain ⟨ha,ha'⟩ := segment p r T t s true false hs.1 (fun u hu => by
      simp [green,branch,hu.2.le.trans h,not_le.mpr hu.2])
    obtain ⟨hb,hb'⟩ := segment p r T t s true true h (fun u hu => by
      simp [green,branch,hu.1.le,hu.2.le])
    obtain ⟨hc,hc'⟩ := segment p r T t s false true ht.2 (fun u hu => by
      simp [green,branch,not_le.mpr hu.1,h.trans hu.1.le])
    refine ⟨(ha.trans hb).trans hc,?_⟩
    rw [←intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
      ←intervalIntegral.integral_add_adjacent_intervals ha hb,ha',hb',hc',at_start,at_end,
      green,green,if_pos h,if_pos h]
    change _ = branch r T true t s - branch p T true t s
    rw [←jump_left p r T t s hT true,←jump_right p r T t s hT true]
    abel
  have h' := le_of_not_ge h
  obtain ⟨ha,ha'⟩ := segment p r T t s true false ht.1 (fun u hu => by
    simp [green,branch,hu.2.le,not_le.mpr (hu.2.trans_le h')])
  obtain ⟨hb,hb'⟩ := segment p r T t s false false h' (fun u hu => by
    simp [green,branch,not_le.mpr hu.1,not_le.mpr hu.2])
  obtain ⟨hc,hc'⟩ := segment p r T t s false true hs.2 (fun u hu => by
    simp [green,branch,not_le.mpr (h'.trans_lt hu.1),hu.1.le])
  refine ⟨(ha.trans hb).trans hc,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
    ←intervalIntegral.integral_add_adjacent_intervals ha hb,ha',hb',hc',at_start,at_end,
    green,green,if_neg h,if_neg h]
  change _ = branch r T false t s - branch p T false t s
  rw [←jump_left p r T t s hT false,←jump_right p r T t s hT false]
  abel

def empty := {p with g := 0}

theorem unperturbed : generator (empty p) = (kinetic p:ℂ) • beta := by
  rw [generator_split,mixing]
  have he : vhop (empty p).g (empty p).τ (empty p).k = 0 := by
    rw [vhop_apply (empty p).ht]; simp [empty]
  have hn : alpha 0 = 0 := norm_eq_zero.mp (by rw [alpha_norm,norm_zero])
  rw [he,hn,add_zero]
  rfl

theorem insert_hop (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    green p T t s - green (empty p) T t s =
      -(∫ u in (0:ℝ)..T,green (empty p) T t u * mixing p * green p T u s) := by
  have h := (resolvent_identity (empty p) p ht hs).2
  have hh : generator (empty p) - generator p = -mixing p := by
    rw [unperturbed,generator_split]; abel
  simp only [insertion,hh,mul_neg,neg_mul,intervalIntegral.integral_neg] at h
  exact h.symm

end UV.FixedShell

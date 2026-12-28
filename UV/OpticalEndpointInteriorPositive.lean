import UV.OpticalEndpointInteriorColumn
import UV.OpticalEndpointInteriorReach

/-! Strict positivity at every positive time, with no common-support assumption and no uniform lower bound at either boundary. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace InteriorHeat

theorem earlier_zero {t T r s : ℝ} (ht : 0<t) (hT : t≤T)
    (hr : r∈core) (hs : s∈core) (h : value T r s=0) :
    neutralFriedrichsKernel t r s=0 := by
  obtain ⟨p,q⟩ := neutral_friedrichs_kernel_nonnegative ht hr hs
  refine Complex.ext ?_ q
  rcases hT.eq_or_lt with rfl|hp
  · exact h
  refine (lt_or_eq_of_le p).elim (fun k => False.elim ?_) (fun k => k.symm)
  have a := sub_pos.mpr hp
  have g := join_positive ht a hr hs hs k (diagonal_positive a hs)
  rw [add_sub_cancel,h] at g
  exact (lt_irrefl _) g

theorem strict_heat {T r s : ℝ} (hT : 0<T) (hr : r∈core) (hs : s∈core) :
    0<(neutralFriedrichsKernel T r s).re := by
  refine lt_of_le_of_ne (neutral_friedrichs_kernel_nonnegative hT hr hs).1 ?_
  intro h
  have vanish : ∀ n : ℕ, value ((5/4)^n*T) r s=0 := by
    intro n
    induction n with
    | zero => rw [pow_zero,one_mul];exact h.symm
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact congrArg Complex.re (extend_kernel (by positivity) hr hs
        (fun _ ht he => earlier_zero ht he hr hs ih))
  obtain ⟨t,ht,he⟩ := reach_everywhere hr hs
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/T) (show (1:ℝ)<5/4 by norm_num)
  exact he.ne' (congrArg Complex.re (earlier_zero ht ((div_lt_iff₀ hT).mp hn).le hr hs (vanish n)))

theorem strict_transition {T r s : ℝ} (hT : 0<T) (hr : r∈core) (hs : s∈core) :
    0<neutralGroundTransition T r s :=
  div_pos (mul_pos (mul_pos (exp_pos _) (strict_heat hT hr hs))
    (neutral_first_regular_mode.2.2.2.1 s hs)) (neutral_first_regular_mode.2.2.2.1 r hr)

end InteriorHeat

end UV.OpticalMoment

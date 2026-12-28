import UV.ZeroKuboVacAction

/-! The empty harmonic mode carries no total scalar charge on any carrier slice. The signed interval sum vanishes in L² without balancing distinct spatial profiles. The nonzero modes retain every self and cross term. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


theorem neutral_packet (p : Packet) :
    (∑ j,gate (p.2.2 j).1 (p.2.2 (finRotate _ j)).1)=0 := by
  let x := fun j => (p.2.2 j).1
  let G := ∑ j,gate (x j) (x (finRotate _ j))
  have h (i : Tone) : ⟪clockBasis i,G⟫=0 := by
    let f := fun j => ∫ t in (0:ℝ)..x j,sound i t
    have he (j) : ⟪clockBasis i,gate (x j) (x (finRotate _ j))⟫ = f (finRotate _ j)-f j :=
      (gate_sound _ _ _).trans (primitive_move _ _ (sound_cont i))
    simp only [G,inner_sum,he,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate _) f,sub_self]
  have hg := (clock_sum G).tsum_eq
  simp only [h,zero_pow (by decide : 2≠0),tsum_zero] at hg
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hg.symm)

theorem self_cross {I : Type} [Fintype I] (b : I → ℝ) (P : I → Packet)
    (R a : ℝ) (k : Mode) (r : Bool) :
    ‖chargeDensity R a b P k r‖^2=
      ∑ i,∑ j,b i*b j*⟪instant R a (P i) k r,instant R a (P j) k r⟫ := by
  rw [←real_inner_self_eq_norm_sq,chargeDensity,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]

theorem overlap (t u v w : ℝ) (h₁ : t≤u) (h₂ : v≤w) :
    ⟪gate t u,gate v w⟫=volume.real (Ioc t u ∩ Ioc v w) := by
  rw [gate,gate,if_pos h₁,if_pos h₂,strip,strip,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]

end UV.SlabPhoton.Vacuum

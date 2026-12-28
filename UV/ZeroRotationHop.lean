import UV.ZeroWilsonSymmetry
import UV.ZeroThermalPacket
import UV.SoftTorusPhotonLimit

/-! Orthogonal covariance of each coincident contact and the massive heat inverse. The sector-plane isometry acts on the actual spin matrices. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

variable {L : Motion} (S : SpinAction L) {r : ℕ} {m a : ℝ}

theorem heat_inverse (hm : 0<m) (a : ℝ) (k : K) :
    rotate S (propagator m a k) = propagator m a (L k) := by
  rw [UV.ThermalTrace.heat_leg hm,UV.ThermalTrace.heat_leg hm,L.norm_map,←map_smul]
  simpa only [relative_chord_free_leg hm] using rotate_massive S hm (exp (-(a^2*‖k‖^2)) • k)

variable (u w : Fin r → UnitVector K) (c : Fin r → ℝ)
  (hw : ∀ i,(w i).val = c i • L (u i).val) (p : Q r)

include hw in
theorem heat_contact (a : ℝ) (T : Finset (Fin r)) (k : K) :
    markedSourceHop a w (L ∘ p) T (L k) =
      (∏ i∈T,(c i : ℂ)) • rotate S (markedSourceHop a u p T k) := by
  unfold markedSourceHop
  rw [←L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
      (fun z => (phase (L k) z * ∏ i∈T,chordLeg (w i) ((L ∘ p) i) 0 z) • spinKernel a z),
    ←(rotate S).integral_comp_comm,←integral_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only [Function.comp_apply]
  rw [rotate_phase,show (∏ i∈T,chordLeg (w i) (L (p i)) 0 (L z)) =
    ∏ i∈T,(c i:ℂ)*chordLeg (u i) (p i) 0 z from Finset.prod_congr rfl
      fun i _ => rotate_mark (hw i) _ _,Finset.prod_mul_distrib,map_smul,rotate_kernel,smul_smul]
  congr 1
  ring

include hw in
theorem heat_entry (m a : ℝ) (T J : Finset (Fin r)) (hJ : J⊂T) (k : K) :
    massEntry m a w (L ∘ p) T J (L k) =
      (∏ i∈T\J,(c i:ℂ)) • rotate S (massEntry m a u p T J k) := by
  have hn := (Finset.ssubset_iff_subset_ne.mp hJ).2.symm
  simp only [massEntry,if_neg hn,zero_add,Function.comp_apply,←map_sum,←map_add]
  exact heat_contact S u w c hw p a _ _

include hw in
theorem heat_jet (hm : 0<m) (ha : 0<a) (T : Finset (Fin r)) (k : K) :
    massJet m a w (L ∘ p) T (L k) =
      (∏ i∈T,(c i:ℂ)) • rotate S (massJet m a u p T k) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      rw [empty_jet hm ha,empty_jet hm ha,Finset.prod_empty,one_smul,heat_inverse S hm]
    rw [massJet_strict w _ hm ha,massJet_strict u _ hm ha,if_neg h.ne_empty,
      zero_sub,zero_sub,rotate_mul,heat_inverse S hm,map_neg,map_sum]
    rw [←mul_smul_comm,smul_neg,Finset.smul_sum]
    have e : L k + ∑ i∈T,(L ∘ p) i = L (k+∑ i∈T,p i) := by rw [map_add,map_sum]; rfl
    rw [e]
    congr 2
    apply Finset.sum_congr rfl
    intro J hJ
    have hs := Finset.mem_ssubsets.mp hJ
    rw [heat_entry S u w c hw p _ _ _ _ hs,ih J hs,smul_mul_smul,
      Finset.prod_sdiff hs.1,rotate_mul]

end UV.HeatRotation
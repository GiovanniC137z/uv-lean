import UV.ZeroBoxModes

/-! After the charged frequency integration, one uniformly bounded translation derivative in each coordinate suffices for joint continuity. In particular the auxiliary fraction integrals do not need a common compact momentum domain. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]

omit [MeasurableSpace S] in
theorem mixed_cont {A : ℝ} (ha : 0≤A) {f : S × (L → V) → ℂ}
    (h : Mixed step 1 A f) (s : S) : Continuous (fun q => f (s,q)) := by
  have he (p q : L → V) :
      ‖f (s,p)-f (s,q)‖ ≤ ((Fintype.card (L × Fin 4):ℝ)*A)*‖p-q‖ := by
    let t := fun j : L × Fin 4 => (p-q) j.1 j.2
    let v := fun j => nudge j (t j)
    have hs : ∑ j,v j=p-q := by
      rw [Fintype.sum_prod_type]
      simp only [v,t,nudge_sum]
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        exact Pi.single_eq_of_ne hi.symm _
      · simp
    have hd (U : Finset (L × Fin 4)) :
        ‖f (s,q+∑ j∈U,v j)-f (s,q)‖ ≤ U.card*(A*‖p-q‖) := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert j U hj ih =>
        let x := q+∑ i∈U,v i
        have ht : ‖t j‖≤‖p-q‖ :=
          (PiLp.norm_apply_le ((p-q) j.1) j.2).trans (norm_le_pi_norm (p-q) j.1)
        have hu := ((h.2 j (t j)).bound (s,x)).trans (mul_le_mul_of_nonneg_left ht ha)
        rw [Finset.sum_insert hj,add_comm (v j),←add_assoc,Finset.card_insert_of_notMem hj,
          Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (A*_)]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (f (s,x)) _).trans (add_le_add hu ih)
    simpa only [hs,show q+(p-q)=p by abel,Finset.card_univ,mul_assoc] using hd Finset.univ
  suffices LipschitzWith ⟨(Fintype.card (L × Fin 4):ℝ)*A,by positivity⟩
      (fun q => f (s,q)) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact he x y

end UV.BoxLimit
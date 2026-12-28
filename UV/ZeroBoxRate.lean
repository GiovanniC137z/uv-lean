import UV.ZeroBoxStep

/-! Induction on spatial derivatives. Applying the previous error estimate to a derivative gains one power of the mesh. The constant is independent of the offset. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

def Depth : ℕ → ℝ → (Spatial → ℂ) → Prop
  | 0,A,f => Sampled A f ∧ ∀ p,‖f p‖≤A
  | n+1,A,f => (Sampled A f ∧ ∀ p,‖f p‖≤A) ∧
      ∀ i,∃ g,Slope i f g ∧ Depth n A g

variable {n : ℕ} {A B d : ℝ} {f g : Spatial → ℂ}

theorem Depth.base (h : Depth n A f) : Sampled A f ∧ ∀ p,‖f p‖≤A := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Depth.mono (h : Depth n A f) (ht : A≤B) : Depth n B f := by
  have hw : Sampled B f ∧ ∀ p,‖f p‖≤B :=
    ⟨h.base.1.mono ht,fun p => (h.base.2 p).trans ht⟩
  induction n generalizing f with
  | zero => exact hw
  | succ n ih =>
    refine ⟨hw,fun i => ?_⟩
    obtain ⟨w,he,hg⟩ := h.2 i
    exact ⟨w,he,ih hg ⟨hg.base.1.mono ht,fun p => (hg.base.2 p).trans ht⟩⟩

theorem Depth.add (h : Depth n A f) (k : Depth n B g) : Depth n (A+B) (fun p => f p+g p) := by
  induction n generalizing f g with
  | zero =>
    exact ⟨h.base.1.add k.base.1,fun p => (norm_add_le _ _).trans
      (add_le_add (h.base.2 p) (k.base.2 p))⟩
  | succ n ih =>
    refine ⟨⟨h.base.1.add k.base.1,fun p => (norm_add_le _ _).trans
      (add_le_add (h.base.2 p) (k.base.2 p))⟩,fun i => ?_⟩
    obtain ⟨u,hu,hi⟩ := h.2 i
    obtain ⟨w,hw,hj⟩ := k.2 i
    exact ⟨_,fun x t => (hu x t).add (hw x t),ih hi hj⟩

theorem Sampled.translate (h : Sampled A f) (a : Spatial) :
    Sampled A (fun p => f (p+a)) := by
  refine ⟨h.meas.comp (measurable_id.add_const a),h.int.comp_add_right _,?_,?_⟩
  · rw [integral_add_right_eq_self (fun x => ‖f x‖)]; exact h.cost
  intro d hd hd' b
  simpa only [add_assoc] using h.grid _ hd hd' (b+a)

theorem across_cube {d M : ℝ} (hd : 0<d) {F : Spatial → ℂ}
    (h : ∀ a i (s : ℝ), ‖s‖≤d → ‖F (a+s • (axis i).val)-F a‖≤M)
    (a y : Spatial) (hy : y ∈ tile d) :
    ‖F a-F (y+a)‖ ≤ 3*M := by
  let v (i : Fin 3) := y i • (axis i).val
  have hv : ∑ i,v i = y := by
    ext j
    change (EuclideanSpace.proj j : Spatial →L[ℝ] ℝ) (∑ i,v i) = y j
    rw [map_sum]
    change (∑ i,v i j) = y j
    simp [v,axis,EuclideanSpace.single_apply]
  have hu (s : Finset (Fin 3)) :
      ‖F (a+∑ i∈s,v i)-F a‖ ≤ s.card * M := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let x := a+∑ j∈s,v j
      rw [Finset.sum_insert hi,add_comm (v i),←add_assoc,Finset.card_insert_of_notMem hi,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ M]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (F x) _).trans
        (add_le_add (h x i _ (small_tile hd hy i)) ih)
  rw [norm_sub_rev,add_comm y]
  simpa only [hv,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using hu Finset.univ

theorem quadrature (hd : 0<d) (hd' : d≤1) (h : Depth n A f) (a : Spatial) :
    ‖sumAt d f a - ∫ x,f x‖ ≤ (2*A)*(3*d)^n := by
  induction n generalizing f a with
  | zero =>
    rw [pow_zero,mul_one,two_mul]
    exact (norm_sub_le ..).trans (add_le_add
      ((norm_integral_le_integral_norm _).trans (h.base.1.grid d hd hd' a).2)
      ((norm_integral_le_integral_norm _).trans h.base.1.cost))
  | succ n ih =>
    have hl (b : Spatial) (i : Fin 3) (s : ℝ) (hs : ‖s‖≤d) :
        ‖sumAt d f (b+s • (axis i).val)-sumAt d f b‖ ≤ d*((2*A)*(3*d)^n) := by
      obtain ⟨g,he,hg⟩ := h.2 i
      have hi := slope_zero h.base.1 hg.base.1 hg.base.2 he
      rw [mesh_increment h.base.1 hg.base.1 hg.base.2 he hd hd',norm_smul]
      refine mul_le_mul hs ?_ (norm_nonneg _) hd.le
      have ht : ∀ᵐ t : ℝ ∂segment,‖sumAt d g (b+(t*s) • (axis i).val)‖≤(2*A)*(3*d)^n :=
        ae_of_all _ fun t => by simpa only [hi,sub_zero] using ih hg (b+(t*s) • (axis i).val)
      simpa using norm_integral_le_of_norm_le_const ht
    have he : ‖sumAt d (fun x => f (x+a)) 0 - ∫ x,f (x+a)‖ ≤ 3*(d*((2*A)*(3*d)^n)) := by
      apply (h.base.1.translate a).error hd hd'
      intro y hy
      simpa only [sumAt,add_zero,add_assoc] using across_cube hd hl a y hy
    rw [integral_add_right_eq_self f] at he
    simp only [sumAt,add_zero] at he
    exact he.trans_eq (by ring)

end UV.BoxLimit
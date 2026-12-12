import UV.HeatLinkLogSewing

/-! Equicontinuity of complete heat-link vertices in internal transfers
while the external momenta approach zero. An extra mixed difference
retains every external Ward factor. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator Topology
namespace UV.HeatLinkMarks.Soft
variable {r : ℕ} {a m C : ℝ}

private theorem mixed_step_ward (S : Finset (Fin r)) (F : Field r)
    (h : Mixed true (S.card+1) C F)
    (hw : ∀ i∈S,∀ q : Q r,q i=0 → (∫ k,F q k)=0)
    (i : Fin r) (hi : i∉S) (x : K) (p : Q r) :
    ‖(∫ k,F (p+Pi.single i x) k)-(∫ k,F p k)‖ ≤ C*w x * ∏ j∈S,w (p j) := by
  have he (z : Q r) : (∫ k,step i x F z k) = (∫ k,F (z+Pi.single i x) k) - ∫ k,F z k :=
    integral_sub ((h.cap _).mass rfl).1 ((h.cap _).mass rfl).1
  rw [←he]
  apply mixed_ward_bound S _ (h.2 i x)
  intro j hj z hz
  have hn : j ≠ i := by rintro rfl; contradiction
  rw [he,hw j hj _ (by simp [Pi.single_eq_of_ne hn,hz]),hw j hj z hz,sub_zero]

def externalScale (S : Finset (Fin r)) (p : Q r) := ∏ i∈S,w (p i)

theorem externalScale_nn (S : Finset (Fin r)) (p : Q r) : 0 ≤ externalScale S p :=
  Finset.prod_nonneg fun _ _ => w_nn _

private theorem telescoping (S : Finset (Fin r)) (F : Q r → M)
    (H : ∀ i∉S,∀ x p,‖F (p+Pi.single i x)-F p‖ ≤ C*w x * externalScale S p)
    (p q : Q r) (he : ∀ i∈S,q i=p i) :
    ‖F q-F p‖ ≤ C*(∑ i∈Sᶜ,w (q i-p i)) * externalScale S p := by
  let z := fun T : Finset (Fin r) => p + ∑ i∈T,Pi.single i (q i-p i)
  have hz (T : Finset (Fin r)) (ht : T⊆Sᶜ) : externalScale S (z T) = externalScale S p := by
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j∉T := fun hj' => Finset.mem_compl.mp (ht hj') hj
    simp [z,Finset.sum_apply,Pi.single_apply,hn]
  have h (T : Finset (Fin r)) (ht : T⊆Sᶜ) :
      ‖F (z T) - F p‖ ≤ C*(∑ i∈T,w (q i-p i)) * externalScale S p := by
    induction T using Finset.induction_on with
    | empty => simp [z]
    | @insert i T hi ih =>
      obtain ⟨ha,hb⟩ := Finset.insert_subset_iff.mp ht
      have h := H i (Finset.mem_compl.mp ha) (q i-p i) (z T)
      rw [hz T hb] at h
      have eq : z (insert i T) = z T + Pi.single i (q i-p i) := by
        unfold z; rw [Finset.sum_insert hi]; abel
      rw [eq,Finset.sum_insert hi,mul_add,add_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (F (z T)) _).trans (add_le_add h (ih hb))
  have e : z Sᶜ=q := by
    funext i
    by_cases hi : i∈S
    · simp [z,Finset.sum_apply,Pi.single_apply,hi,he i hi]
    · simp [z,Finset.sum_apply,Pi.single_apply,hi]
  simpa only [e] using h Sᶜ (Finset.Subset.refl _)

private theorem integrated_step (S : Finset (Fin r)) (F : ℝ → Field r)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi m))
    (hint : ∀ p,IntegrableOn (fun v => ∫ k,F (max m v) p k) (Ioi m))
    (H : ∀ v,m≤v → Mixed true (S.card+1) (g v) (F v))
    (hw : ∀ v,m≤v → ∀ j∈S,∀ q : Q r,q j=0 → (∫ k,F v q k)=0)
    (i : Fin r) (hi : i∉S) (x : K) (p : Q r) :
    ‖(∫ v in Ioi m, ∫ k,F (max m v) (p+Pi.single i x) k) -
      (∫ v in Ioi m, ∫ k,F (max m v) p k)‖ ≤
      (∫ v in Ioi m,g v)*w x * externalScale S p := by
  rw [←integral_sub (hint _) (hint _),←integral_mul_const,←integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((hint _).sub (hint _)).norm ((hg.mul_const _).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : m≤v := le_of_lt hv
  simp only [Pi.sub_apply,max_eq_right hv']
  exact mixed_step_ward S _ (H v hv') (hw v hv') i hi x p

def loopMatrix (a m : ℝ) (u : Fin r → UnitVector K) (p : Q r) :=
  ∫ v in Ioi m, ∫ k,jetDensity m a u p v k

theorem loopMatrix_shift (hr : 0<r) (ha : 0<a) (hm : 0<m) (S : Finset (Fin r)) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : Fin r → UnitVector K) (p q : Q r),
      (∀ i∈S,q i=p i) → ‖loopMatrix a m u q-loopMatrix a m u p‖ ≤
        C*(∑ i∈Sᶜ,w (q i-p i)) * externalScale S p := by
  let T := (Finset.univ : Finset (Fin r))
  have ht : T.Nonempty := ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  obtain ⟨B,hB,H⟩ := mixed_jet (S.card+1) hm ha T ht
  obtain ⟨_,_,J⟩ := integrated_massJet_soft hr hm ha
  let g := fun v : ℝ => B*v⁻¹^2
  have hg : IntegrableOn g (Ioi m) := by
    have hi : Integrable (fun v : ℝ => v^(-2:ℝ)) (volume.restrict (Ioi m)) :=
      integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) hm
    apply (hi.const_mul B).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change B*v^(-2:ℝ) = B*v⁻¹^2
    rw [rpow_neg (hm.trans hv).le,rpow_two,inv_pow]
  refine ⟨∫ v in Ioi m,g v,integral_nonneg (fun v => mul_nonneg hB (sq_nonneg _)),fun u => telescoping S _ ?_⟩
  intro i hi x p
  have hint (q : Q r) : IntegrableOn (fun v => ∫ k,jetDensity m a u q v k) (Ioi m) :=
    (J u q).1.integral_prod_left
  exact integrated_step S (fun v q => massJet v a u q T) g hg hint (fun v hv => H v hv u)
    (fun v hv j _ q hq => massJet_ward (hm.trans_le hv) ha u q T j (Finset.mem_univ _) hq) i hi x p

end UV.HeatLinkMarks.Soft

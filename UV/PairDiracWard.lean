import UV.PairDiracTranslate
import UV.PairDiracSubtract
import UV.PairDiracRegular

/-! Cancellation of a constant insertion under the charged integral.
First take a nonzero displacement along the source vector and
integrate the exact finite Ward identity by translation invariance.
Continuity in the displacement then handles the constant field. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {S M : Finset ι} {a : ι}
    {u : ι → Momentum} (hu : ∀ i,‖u i‖≤1) (q : ι → Momentum) (z : Line)
include hu

theorem full_int (M S : Finset ι) : Integrable (jet z u q M packet S) := by
  have h := jets_word (X:=Unit) (u:=fun _ => u) (q:=fun _ => q) (w:=fun _ => z.1)
    z.2 continuous_const (fun _ => continuous_const) (fun _ => hu)
    (fun _ => continuous_const) M packet S
  rw [packet_grade] at h
  exact word_int h ()

theorem longitudinal_zero (hm : a∉M) (ha : a∉S) :
    (∫ k,jet z u (Function.update q a 0) M packet (insert a S) k)=0 := by
  let r := fun (t : ℝ) => Function.update q a (t • u a)
  let J := fun t k => jet z u (r t) M packet (insert a S) k
  have hq (i : ι) : Continuous (fun t => r t i) := by
    by_cases h : i=a
    · subst i; simp only [r,Function.update_self];fun_prop
    · simp only [r,Function.update_of_ne h];exact continuous_const
  have h := jets_word (u:=fun _ => u) (q:=r) (w:=fun _ => z.1) z.2 continuous_const
    (fun _ => continuous_const) (fun _ => hu) hq M packet (insert a S)
  rw [packet_grade] at h
  have hc : Continuous (fun t => ∫ k,J t k) := word_cont h
  have he (t : ℝ) (ht : t≠0) : (∫ k,J t k)=0 := by
    let A := jet z u q M packet S
    have ha' : Integrable A := full_int hu q z M S
    have hs (k) : t • J t k = A (k+t • u a)-A k :=
      (shift_insert (u:=u) (z:=z) (cs:=packet) hm ha
        (fun i hi => (Function.update_of_ne hi _ _).symm) (Function.update_self _ _ _) k).symm
    have ht' : t • (∫ k,J t k)=0 := by
      rw [←integral_smul]
      simp_rw [hs]
      rw [integral_sub (ha'.comp_add_right _) ha',integral_add_right_eq_self,sub_self]
    exact (smul_eq_zero.mp ht').resolve_left ht
  have hlim : Tendsto (fun t => ∫ k,J t k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t (ne_of_gt (mem_Ioi.mp ht))).symm
  have h0 := tendsto_nhds_unique (hc.continuousWithinAt (x:=0)) hlim
  simpa only [J,r,zero_smul] using h0

theorem subtract_one (hm : a∉M) (ha : a∈S) :
    (∫ k,jet z u q M packet S k)=(∫ k,jet z u q (insert a M) packet S k) := by
  apply sub_eq_zero.mp
  rw [←integral_sub (full_int hu q z _ _) (full_int hu q z _ _)]
  have he := longitudinal_zero hu q z hm (Finset.notMem_erase a S)
  rw [Finset.insert_erase ha] at he
  apply Eq.trans _ he
  exact integral_congr_ae (ae_of_all _ fun k => constant_insert hm ha
    (fun i hi => (Function.update_of_ne hi _ _).symm) (Function.update_self _ _ _) k)

theorem gauge_at_root (S : Finset ι) :
    (∫ k,jet z u q ∅ packet S k)=(∫ k,jet z u q S packet S k) := by
  suffices ∀ M : Finset ι, M⊆S →
      (∫ k,jet z u q ∅ packet S k)=(∫ k,jet z u q M packet S k) from this S (Finset.Subset.refl S)
  intro M
  induction M using Finset.induction_on with
  | empty => exact fun _ => rfl
  | @insert a M ha ih =>
    intro h
    exact (ih ((Finset.subset_insert _ _).trans h)).trans
      (subtract_one hu q z ha (h (Finset.mem_insert_self _ _)))

theorem charge_tadpole (a : ι) (h : q a=0) :
    (∫ k,jet z u q ∅ packet {a} k)=0 := by
  have he : Function.update q a (0:Momentum)=q := by
    rw [←h,Function.update_eq_self]
  simpa [he] using longitudinal_zero hu q z (M:=∅) (S:=∅)
    (Finset.notMem_empty a) (Finset.notMem_empty a)

end UV.PairPlane.Diagonal

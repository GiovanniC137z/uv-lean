import UV.ZeroCollarTrial
import UV.ZeroCollarPartition

/-! A finite-dimensional sampling argument for the singular radial spectrum. Low modes inject into the values at the subdivision nodes, allowing two boundary slots per outer cell. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x w : ℝ} {n : ℕ} (B : Tower x)

abbrev Nodes {n : ℕ} (k : Fin n → ℕ) := Σ i,Fin (k i+1)

theorem rank_upper (hx : 0≤x) (hn : 0<n) (k : Fin n → ℕ) (hk : ∀ i,0<k i)
    (s : Finset B.index) (hs : ∀ i∈s,B.rate i≤w)
    (hw : ∀ i : Fin n,w<(π*n*(k i:ℝ))^2+wall x (edge n (i.val+1))) :
    s.card≤Fintype.card (Nodes k) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let j : s ↪ B.index := Function.Embedding.subtype _
  let loc : Nodes k → ℝ := fun p =>
    cut (edge n p.1.val) (edge n (p.1.val+1)) (k p.1) p.2.val
  let T : (s → ℝ) →ₗ[ℝ] (Nodes k → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj (loc i)).comp (waves B j)
  have inj : Function.Injective T := by
    intro c d h
    by_contra hne
    let v := c-d
    have hv : v≠0 := sub_ne_zero.mpr hne
    have hz : T v=0 := by simp [v,h]
    let e := fun i : Fin n => (π*n*(k i:ℝ))^2+wall x (edge n (i.val+1))
    obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
    obtain ⟨hi,he⟩ := waves_form B j v
    have hc := outer_cost hx hn k hk (waves B j v) (slopes B j v)
      (waves_cont B j v) (slopes_cont B j v) (waves_deriv B j v) hi
      (fun l u => congrFun hz ⟨l,u⟩) (w:=e i) (fun l => hmin l (Finset.mem_univ l))
    rw [waves_mass,he] at hc
    have hl : ∑ l,v l^2*B.rate (j l) ≤ w*(∑ l,v l^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      rw [mul_comm w]
      exact mul_le_mul_of_nonneg_left (hs _ l.property) (sq_nonneg _)
    have hp : 0<∑ l,v l^2 := by
      obtain ⟨l,hl⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨l,Finset.mem_univ l,sq_pos_of_ne_zero hl⟩
    exact (not_le.mpr (hw i)) (le_of_mul_le_mul_right (hc.trans hl) hp)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end UV.QuarticTrace
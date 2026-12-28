import UV.ZeroCollarPieces

/-! From exact Dirichlet costs on equal pieces to an independent number of nodal constraints on every cell of the outer partition. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x a b w : ℝ} {n : ℕ}

def boxRate (a b : ℝ) (n : ℕ) := (π/((b-a)/n))^2

theorem split_cost (hx : 0≤x) (ha : 0≤a) (hab : a<b) (hb : b≤1)
    (u g : ℝ → ℝ) (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt u (g r) r)
    (hi : IntervalIntegrable (quad x u g) volume a b) (hn : 0<n)
    (hs : ∀ i : Fin (n+1),u (cut a b n i.val)=0)
    (hw : w≤boxRate a b n+wall x b) :
    w*(∫ r in a..b,u r^2) ≤ ∫ r in a..b,quad x u g r := by
  have h (i : ℕ) (h₁ : i<n) :
      w*(∫ r in cut a b n i..cut a b n (i+1),u r^2) ≤
        ∫ r in cut a b n i..cut a b n (i+1),quad x u g r := by
    obtain ⟨hl,hm,hr⟩ := cut_bounds hab hn h₁
    have hp := ha.trans hl
    have ht := local_cost hx hp hm (hr.trans hb) u g hu hg hd
      (cut_integrable hab hn hi h₁) (hs ⟨i,by omega⟩) (hs ⟨i+1,by omega⟩)
      (wall x b) (wall_le hx (hp.trans_lt hm) hr)
    rw [cut_step] at ht
    exact (mul_le_mul_of_nonneg_right hw (intervalIntegral.integral_nonneg hm.le
      (fun _ _ => sq_nonneg _))).trans ht
  have he := Finset.sum_le_sum (s:=Finset.range n)
    (fun i h₁ => h i (Finset.mem_range.mp h₁))
  rw [←Finset.mul_sum,cut_sum hab hn ((hu.pow 2).intervalIntegrable _ _),
    cut_sum hab hn hi] at he
  exact he

def edge (N : ℕ) := cut 0 1 N

theorem edge_step (N i : ℕ) : edge N (i+1)-edge N i=(N:ℝ)⁻¹ := by
  rw [edge,cut_step,sub_zero,one_div]

theorem outer_cost (hx : 0≤x) (hn : 0<n) (k : Fin n → ℕ) (hk : ∀ i,0<k i)
    (u g : ℝ → ℝ) (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt u (g r) r)
    (hi : IntervalIntegrable (quad x u g) volume 0 1)
    (hs : ∀ i : Fin n,∀ j : Fin (k i+1),
      u (cut (edge n i.val) (edge n (i.val+1)) (k i) j.val)=0)
    (hw : ∀ i : Fin n,w≤(π*n*(k i:ℝ))^2+wall x (edge n (i.val+1))) :
    w*(∫ r in (0:ℝ)..1,u r^2) ≤ ∫ r in (0:ℝ)..1,quad x u g r := by
  have h (i : ℕ) (h₁ : i<n) :
      w*(∫ r in edge n i..edge n (i+1),u r^2) ≤
        ∫ r in edge n i..edge n (i+1),quad x u g r := by
    obtain ⟨hl,hm,hr⟩ := cut_bounds zero_lt_one hn h₁
    apply split_cost hx hl hm hr u g hu hg hd (cut_integrable zero_lt_one hn hi h₁)
      (hk ⟨i,h₁⟩) (hs ⟨i,h₁⟩)
    change w ≤ boxRate (edge n i) (edge n (i+1)) _+_
    rw [boxRate,edge_step,div_div_eq_mul_div,div_inv_eq_mul,mul_right_comm]
    exact hw ⟨i,h₁⟩
  have he := Finset.sum_le_sum (s:=Finset.range n)
    (fun i h₁ => h i (Finset.mem_range.mp h₁))
  unfold edge at he
  rw [←Finset.mul_sum,cut_sum zero_lt_one hn ((hu.pow 2).intervalIntegrable _ _),
    cut_sum zero_lt_one hn hi] at he
  exact he

end UV.QuarticTrace
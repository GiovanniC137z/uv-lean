import UV.PairDiracRepairRoute

/-! Lattice summability of a closed word needs a single summable segment. The summable segment may occur anywhere in the cyclic order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {T : ℝ}

def BoundedSite (d : Vertex X T) (c : X → ℝ) :=
  ∀ x j,d.mass x j ≤ c x

def SummedSite (d : Vertex X T) (c : X → ℝ) :=
  ∀ x, Summable (d.mass x) ∧ (∑' j, d.mass x j) ≤ c x

theorem SummedSite.bounded {d : Vertex X T} {c : X → ℝ} (h : SummedSite d c) :
    BoundedSite d c :=
  fun x j => ((h x).1.le_tsum j fun k _ => d.nonneg x k).trans (h x).2

theorem middle_prod (T : ℝ) (n : ℕ) (A : Circuit) :
    interior T n A = ∏ i ∈ Finset.range n, portCost T (A (i+1)) := by
  induction n generalizing A with
  | zero => simp [interior]
  | succ n ih =>
    rw [interior,ih,Finset.prod_range_succ']
    simp only [rest,zero_add,mul_comm]

theorem full_prod (T : ℝ) (n : ℕ) (A : Circuit) :
    loopCost T n A = ∏ i ∈ Finset.range (n+2),portCost T (A i) := by
  rw [loopCost,middle_prod,Finset.prod_range_succ' _ (n+1),Finset.prod_range_succ]
  simp only [mul_comm]

theorem track_prod (M : Model) (n : ℕ) (D : ℕ → Segment X T) (x : X) (j : Site) :
    loopCost T n (track M D x j) =
      (4*π*T)^(n+2) * ∏ i ∈ Finset.range (n+2),(D i).source.mass x j := by
  have he (i) : portCost T (track M D x j i) = 4*π*T * (D i).source.mass x j := by
    change 2*π*(2*(D i).source.mass x j*T) = _
    ring
  rw [full_prod]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

theorem one_summed {s : Finset ℕ} {r : ℕ} (hr : r ∈ s) (f : ℕ → Site → ℝ)
    (b : ℕ → ℝ) (hn : ∀ i ∈ s,∀ j,0 ≤ f i j)
    (h : ∀ i ∈ s,∀ j,f i j ≤ b i)
    (hs : Summable (f r) ∧ (∑' j,f r j) ≤ b r) :
    Summable (fun j => ∏ i ∈ s,f i j) ∧
    (∑' j, ∏ i ∈ s, f i j) ≤ ∏ i ∈ s,b i := by
  let C := ∏ i ∈ s.erase r,b i
  have hc : 0≤C := Finset.prod_nonneg fun i hi =>
    (hn i (Finset.mem_of_mem_erase hi) 0).trans (h i (Finset.mem_of_mem_erase hi) 0)
  have hh (j : Site) : (∏ i ∈ s, f i j) ≤ f r j*C := by
    rw [←Finset.mul_prod_erase _ _ hr]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
      (fun i hi => hn i (Finset.mem_of_mem_erase hi) j)
      (fun i hi => h i (Finset.mem_of_mem_erase hi) j)) (hn r hr j)
  have hf := (hs.1.mul_right C).of_nonneg_of_le (fun j =>
    Finset.prod_nonneg fun i hi => hn i hi j) hh
  refine ⟨hf,(hf.tsum_le_tsum hh (hs.1.mul_right C)).trans ?_⟩
  rw [tsum_mul_right,←Finset.mul_prod_erase s b hr]
  exact mul_le_mul_of_nonneg_right hs.2 hc

end UV.FixedShell

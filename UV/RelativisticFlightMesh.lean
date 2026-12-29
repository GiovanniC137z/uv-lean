import UV.RelativisticFlightIncrement
import UV.RelativisticFlightGeometric

/-! Sampling at the left endpoint of each cell. The exact two-time phase variance gives convergence along the mesh for almost every flight and almost every carrier time. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def node (T:ℝ) (n i:ℕ):ℝ:=T*i/4^n
def tick (T:ℝ) (n i:ℕ):=Ioc (node T n i) (node T n (i+1))

theorem node_zero (T:ℝ) (n:ℕ):node T n 0=0:=by simp [node]
theorem node_end (T:ℝ) (n:ℕ):node T n (4^n)=T:=by
  unfold node;push_cast;field_simp
theorem node_mono (h:0<T) (n:ℕ):Monotone (node T n):=by
  intro i j a
  unfold node;gcongr
theorem node_lo (h:0<T) (n i:ℕ):0≤node T n i:=
  (node_zero T n).symm.le.trans (node_mono h n (Nat.zero_le _))
theorem node_hi (h:0<T) {n i:ℕ} (a:i≤4^n):node T n i≤T:=
  (node_mono h n a).trans_eq (node_end T n)
theorem tick_length (T:ℝ) (n i:ℕ):node T n (i+1)-node T n i=T/4^n:=by
  unfold node;push_cast;ring

theorem tick_cover (T:ℝ) {t:ℝ} (ht:t∈Ioc 0 T) (n:ℕ):
    ∃ i∈Finset.range (4^n),t∈tick T n i:=by
  have g:∃ j,t≤node T n j:=⟨4^n,(node_end T n).symm ▸ ht.2⟩
  have a:=Nat.find_spec g
  have b:=Nat.find_min' g (show t≤node T n (4^n) by rw [node_end];exact ht.2)
  have u:Nat.find g≠0:=by
    intro e;rw [e,node_zero] at a;exact ht.1.not_ge a
  have l:Nat.find g-1<Nat.find g:=by omega
  exact ⟨Nat.find g-1,Finset.mem_range.mpr (l.trans_le b),lt_of_not_ge (Nat.find_min g l),
    by rwa [show Nat.find g-1+1=Nat.find g by omega]⟩

def sample (T:ℝ) (p:S) (n:ℕ) (w:Track) (t:ℝ):ℂ:=
  ∑ i∈Finset.range (4^n),(tick T n i).indicator (fun _=>Z p (node T n i) w) t

theorem sample_at (h:0<T) (p:S) (w:Track) {t:ℝ} {n i:ℕ} (b:i∈Finset.range (4^n))
    (a:t∈tick T n i):sample T p n w t=Z p (node T n i) w:=by
  rw [sample,Finset.sum_eq_single_of_mem i b,indicator_of_mem a]
  intro j _ hj
  apply indicator_of_notMem
  rcases hj.lt_or_gt with lt|lt
  · exact fun u=>a.1.not_ge (u.2.trans (node_mono h n (show j+1≤ i from lt)))
  exact fun u=>u.1.not_ge (a.2.trans (node_mono h n (show i+1≤j from lt)))

theorem sample_m {W:Type} [MeasurableSpace W] {v:W→Track} {u:W→ℝ}
    (T:ℝ) (p:S) (n:ℕ) (a:Measurable v) (b:Measurable u):
    Measurable (fun y=>sample T p n (v y) (u y)):=by
  exact Finset.measurable_sum _ fun i _=>Measurable.ite (b measurableSet_Ioc)
    ((Z_m _ _).comp a) measurable_const


end UV.Flight

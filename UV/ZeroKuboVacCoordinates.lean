import UV.ZeroKuboVacProfiles
import UV.ZeroKuboVacSeries

/-! The rows of the path-current map in the countable Gaussian coordinates. The two quadratures and all three projected unit axes are retained. The independent scalar channel uses the same signed carrier intervals as the vacuum determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R : ℝ}
    (hr : 0<R) (a : ℝ) (Y : Coords s n)

def embed (s : Finset Mode) (n : Finset Tone) : Board s n ↪ Key :=
  ⟨fun i => (i.1.val,i.2.1,i.2.2.val),by
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Prod.ext (congrArg (fun b => b.2.1) h) (Subtype.ext (congrArg (fun b => b.2.2) h)))⟩

def row (hr : 0<R) (a : ℝ) (w : Wind) (x y : Step) (i : Key) :=
  ⟪clockBasis i.2.2,linkSource hr a w x y i.1 i.2.1⟫

theorem link_action (w : Wind) (x y : Step) :
    link (fields hr a Y) w x y =
      ∑ i : s,∑ j : Port,⟪signal Y i j,linkSource hr a w x y i j⟫ := by
  let z := push R w x y
  change (∫ t in x.1..y.1,φ R a Y (t,x.2))+
    (∫ t in (0:ℝ)..1,A hr a Y (y.1,x.2+t • z) z)=_
  have hv (r : Bool) : IntervalIntegrable (fun t => scalarLine R a Y r (t,x.2))
      volume x.1 y.1 :=
    ((scalar_cont a Y R r).comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..
  have ht (d : Ray) : IntervalIntegrable
      (fun t : ℝ => vectorLine hr a Y d (y.1,x.2+t • z) z) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have h := vector_cont hr a Y d
    fun_prop
  simp only [φ,A,ContinuousLinearMap.sum_apply]
  rw [intervalIntegral.integral_finset_sum (fun r _ => hv r),
    intervalIntegral.integral_finset_sum (fun d _ => ht d)]
  simp only [scalar_profile,vector_profile]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Ray)),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [port_sum]
  rfl

theorem link_row (w : Wind) (x y : Step) :
    link (fields hr a Y) w x y =
      ∑ i : Board s n,Y i * row hr a w x y (embed s n i) := by
  rw [link_action]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [signal,sum_inner,real_inner_smul_left]
  rfl

def feature (hr : 0<R) (a : ℝ) {k : ℕ} (P : Path k) (i : Key) :=
  ∑ j, row hr a (P.1 j) (P.2 j) (P.2 (finRotate _ j)) i

theorem expand {k : ℕ} (P : Path k) :
    charge (fields hr a Y) P =
      ∑ i : Board s n,Y i * feature hr a P (embed s n i) := by
  simp only [charge,line,link_row,feature,Finset.mul_sum]
  exact Finset.sum_comm

theorem feature_meas (k : ℕ) (i : Key) : Measurable (fun P : Path k => feature hr a P i) := by
  classical
  let s := ({i.1} : Finset Mode)
  let n := ({i.2.2} : Finset Tone)
  let b : Board s n := (⟨i.1,Finset.mem_singleton_self _⟩,i.2.1,
    ⟨i.2.2,Finset.mem_singleton_self _⟩)
  let y : Coords s n := fun j => if b=j then 1 else 0
  have he : (fun P : Path k => feature hr a P i) = charge (fields hr a y) := by
    funext P
    rw [expand]
    simp only [y,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rfl
  rw [he]
  exact charge_meas ..

end UV.SlabPhoton.Vacuum

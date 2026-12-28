import UV.ZeroKuboPartition
import UV.ZeroKuboSpread
import UV.ZeroKuboAnchored

/-! Weighted row estimates at every displacement and every positive exponential rate. The fourfold spin counting factor is retained. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.SlabPhoton.FiniteHop
variable {I : Type} [Fintype I] {b : Frame} {ε : ℝ} (P : Partition b ε I)

theorem quadrature (f : I → ℝ) :
    Integrable (fun x => f (P.pick x)) (cellVolume b) ∧
    (∫ x,f (P.pick x) ∂cellVolume b)=∑ i,amount P i*f i := by
  classical
  let g (i : I) := (atom P i).indicator (fun _ => f i)
  have hg (i : I) : Integrable (g i) (cellVolume b) :=
    (integrable_const _).indicator (atom_meas P i)
  have he (x) : f (P.pick x)=∑ i,g i x := by
    rw [Finset.sum_eq_single (P.pick x)]
    · exact (indicator_of_mem (show x∈atom P (P.pick x) from rfl) (fun _ => f (P.pick x))).symm
    · intro i _ hi
      exact indicator_of_notMem (show x∉atom P i from Ne.symm hi) _
    · simp
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => hg i)]
  refine ⟨integrable_finset_sum _ (fun i _ => hg i),Finset.sum_congr rfl fun i _ => ?_⟩
  unfold g
  rw [integral_indicator (atom_meas P i),setIntegral_const,smul_eq_mul]
  rfl

theorem sum_amount : (∑ i,amount P i)=(cellVolume b).real univ := by
  simpa using (quadrature P (fun _ => 1)).2.symm

def spreadCost (s : ℝ) := Real.exp s*mass s
omit [Fintype I] in
theorem spreadCost_nn (s : ℝ) : 0≤spreadCost s :=
  mul_nonneg (Real.exp_pos _).le (mass_nonneg _)

theorem quadrature_row {s : ℝ} (hs : 0<s) (he : ε≤1) (x : V) :
    (∑ j,amount P j*exp (-s*sep b x (P.pt j)))≤spreadCost s := by
  obtain ⟨hf,hg⟩ := quadrature P (fun j => exp (-s*sep b x (P.pt j)))
  obtain ⟨hi,hh⟩ := sep_shift b hs x
  rw [←hg,spreadCost]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [←integral_const_mul]
  apply integral_mono_ae hf (hi.const_mul _)
  filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet b)] with y hy
  have h : sep b (P.pt (P.pick y)) y≤1 := by
    apply (sep_le b _ _ 0).trans
    rw [Submodule.coe_zero,zero_add,←dist_eq_norm]
    exact (P.near y hy).trans he
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sep_tri b x (P.pt (P.pick y)) y])

def mesh : Mesh (I × Fin 4) where
  r i := Real.sqrt (amount P i.1)
  d i j := sep b (P.pt i.1) (P.pt j.1)
  r0 _ := sqrt_nonneg _
  d0 _ _ := sep_pos ..
  diag _ := sep_self ..
  symm _ _ := sep_symm ..
  triangle _ _ _ := sep_tri ..

theorem mesh_total : (∑ i, (mesh P).r i^2) = 4*(cellVolume b).real univ := by
  rw [Fintype.sum_prod_type]
  simp only [mesh,Real.sq_sqrt (amount_nn ..),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum,sum_amount]

theorem mesh_row {s : ℝ} (hs : 0<s) (he : ε≤1) :
    Row (mesh P) s (4*spreadCost s) := by
  intro i
  rw [Fintype.sum_prod_type]
  simp only [decay,mesh,Real.sq_sqrt (amount_nn ..),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (quadrature_row P hs he (P.pt i.1)) (by norm_num)

end UV.SlabPhoton.Periodic

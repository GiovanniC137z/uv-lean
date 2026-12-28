import UV.ZeroBoxSnap

/-! Bound the motion of every routed edge when the independent spatial variables are rounded in the same box. No estimate is lost on the unrounded carrier frequency. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  {A : E → Fin n → ℝ} (R : WilsonIncidenceBasis A)

def route (i : E) : ((Fin n → V) × Chart R) →ₗ[ℝ] V where
  toFun p := R.flow p.1 p.2 i
  map_add' x y := by
    ext l
    by_cases hi : i ∈ R.tree
    · simp only [WilsonIncidenceBasis.flow,dif_pos hi,WilsonIncidenceBasis.onTree_component,
        Prod.fst_add,Prod.snd_add,Pi.add_apply,PiLp.add_apply,add_smul,Finset.sum_add_distrib]
      change R.basis.repr (((fun j => x.1 j l)+(fun j => y.1 j l)) - _) _ = _
      rw [add_sub_add_comm,map_add,Finsupp.add_apply]
    · simp [WilsonIncidenceBasis.flow,hi]
  map_smul' a x := by
    ext l
    by_cases hi : i ∈ R.tree
    · simp only [WilsonIncidenceBasis.flow,dif_pos hi,WilsonIncidenceBasis.onTree_component,
        Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,PiLp.smul_apply,RingHom.id_apply,
        smul_eq_mul,←smul_smul,←Finset.smul_sum]
      change R.basis.repr (a • (fun j => x.1 j l) - _) _ = _
      rw [←smul_sub,map_smul,Finsupp.smul_apply]
      rfl
    · simp [WilsonIncidenceBasis.flow,hi]

theorem flow_cont (i : E) :
    Continuous (fun p : (Fin n → V) × Chart R => R.flow p.1 p.2 i) :=
  (route R i).continuous_of_finiteDimensional

theorem time_same (d : ℝ) (b : Fin n → V) (z : Chart R) (i : E) :
    R.flow b (sample d ∘ z) i 0 = R.flow b z i 0 := by
  by_cases hi : i ∈ R.tree
  · simp only [WilsonIncidenceBasis.flow,dif_pos hi,WilsonIncidenceBasis.onTree_component,
      Function.comp_apply,sample_time]
  · simp [WilsonIncidenceBasis.flow,hi,sample_time]

def spatialMap (i : E) : ((Fin n → V) × Chart R) →L[ℝ] Spatial :=
  (spaceProjection.comp (route R i)).toContinuousLinearMap

def budget := 4 * ∑ i, ‖spatialMap R i‖

theorem budget_nn : 0 ≤ budget R := by unfold budget;positivity

theorem sample_norm {I : Type} [Fintype I] (z : I → V) {d : ℝ} (hd : 0<d) :
    ‖sample d ∘ z - z‖ ≤ 4*d := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => sample_error hd (z i)

theorem row_shift {d : ℝ} (hd : 0<d) (b : Fin n → V) (z : Chart R) (i : E) :
    ‖point (R.flow b (sample d ∘ z) i)-point (R.flow b z i)‖ ≤ budget R*d := by
  let L := spatialMap R i
  change ‖L (b,sample d ∘ z)-L (b,z)‖ ≤ _
  rw [←map_sub]
  refine (L.le_opNorm _).trans ?_
  have h : ‖(b,sample d ∘ z)-(b,z)‖ ≤ 4*d := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    exact max_le (by positivity) (sample_norm z hd)
  have he : ‖L‖ ≤ ∑ i,‖spatialMap R i‖ :=
    Finset.single_le_sum (f:=fun i => ‖spatialMap R i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  exact (mul_le_mul he h (norm_nonneg _) (by positivity)).trans_eq (by unfold budget;ring)

theorem sample_tendsto {I : Type} [Fintype I] {d : ℕ → ℝ} (hd : ∀ i,0<d i)
    (ht : Tendsto d atTop (𝓝 0)) (z : I → V) :
    Tendsto (fun j => sample (d j) ∘ z) atTop (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => sample_norm z (hd j))
    (by simpa using ht.const_mul 4)

end UV.BoxLimit
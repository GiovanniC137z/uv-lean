import UV.PhotonLimitSplitAtom

/-! The cut identity extends to the simultaneous span of all insertions and all oriented links. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join

variable {k:ℝ} (hk:0<k) (c:ℝ) (j:Option (Fin 3))

def room:Submodule ℝ Pack:=
  Submodule.span ℝ {v|∃ b s,0≤s ∧ v=atom hk c j b s}

theorem atom_mem (b:Bool) {s:ℝ} (p:0≤s):atom hk c j b s∈room hk c j:=
  Submodule.subset_span ⟨b,s,p,rfl⟩

theorem Alike.symm {v w:Pack} (h:Alike v w):Alike w v:=by
  unfold Alike
  rw [real_inner_comm v.1,real_inner_comm v.2.1,real_inner_comm v.2.2.1,real_inner_comm v.2.2.2]
  exact h

theorem all_alike (v:Pack) (h:∀ b s,0≤s→Alike v (atom hk c j b s))
    (w:Pack) (e:w∈room hk c j):Alike v w:=by
  induction e using Submodule.span_induction with
  | mem x a=>
    obtain ⟨b,s,p,rfl⟩:=a
    exact h b s p
  | zero=>simp [Alike]
  | add x y _ _ a b=>
    simp only [Alike,Prod.fst_add,Prod.snd_add,inner_add_right] at *
    rw [a,b]
    ring
  | smul r x _ a=>
    simp only [Alike,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right] at *
    rw [a]
    ring

theorem room_sq (v:Pack) (e:v∈room hk c j):
    ‖v.1‖^2=‖v.2.1‖^2+‖v.2.2.1‖^2+‖v.2.2.2‖^2:=by
  have a:=all_alike hk c j v (fun b s p=>
    (all_alike hk c j (atom hk c j b s) (fun d t q=>atom_pair hk c j b d s t p q)
      v e).symm) v e
  simpa only [Alike,real_inner_self_eq_norm_sq] using a

end Join
end UV.PhotonLimit

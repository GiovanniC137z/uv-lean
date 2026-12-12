import UV.ContinueSeamNeutralLog
import UV.NeutralTipStationaryCharge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
The half-line history need not be postulated.  Start with the constructed
Friedrichs unit slab, disintegrate at its initial radius, then apply that
kernel at the terminal radius of each preceding slab.  The two endpoint
measures agree by the proved radial marginal theorem.  The trajectory
calculation below follows the finite-prefix argument in NeutralTipDyadicLaw,
now for entire continuous histories rather than refinement meshes.
-/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory ProbabilityTheory Set Filter Preorder UV.OpticalPairVolume UV.NeutralTipCharge
open scoped ENNReal Topology

abbrev NeutralWindows := ℕ → RadialHistory 1

namespace WindowChain
private abbrev H := RadialHistory 1
private abbrev slab := neutralContinuousRadialLaw zero_lt_one
private local instance : IsProbabilityMeasure slab := neutral_continuous_radial_probability _
private local instance : PolishSpace H := by
  have h : IsOpen {f : C(ℝ,ℝ) | ∀ t ∈ Icc (0:ℝ) 1, 0 < f t} := by
    convert ContinuousMap.isOpen_setOf_mapsTo (X:=ℝ) (Y:=ℝ)
       (isCompact_Icc (a:=0) (b:=1)) (isOpen_Ioi (a:=0)) using 1
  exact h.polishSpace
private local instance : Nonempty H := ⟨⟨ContinuousMap.const _ 1,fun _ _ => zero_lt_one⟩⟩

private def read (s : ℝ) (r : H) := r.val s
private theorem mread (s : ℝ) : Measurable (read s) :=
  ((continuous_eval_const _).comp continuous_subtype_val).measurable

/-- The boundary data of the next slab is precisely the current endpoint. -/
private def fromRadius := condDistrib id (read 0) slab
private instance : IsMarkovKernel fromRadius := by unfold fromRadius; infer_instance
private def nextSlab := fromRadius.comap (read 1) (mread 1)
private instance : IsMarkovKernel nextSlab := by unfold nextSlab; infer_instance

private theorem joined :
    (slab ⊗ₘ nextSlab).map (Prod.map (read 1) id) =
      slab.map (fun x => (read 0 x,x)) := by
  have he : slab.map (read 1) = slab.map (read 0) :=
    (neutral_continuous_radial_marginal zero_lt_one 1).trans
      (neutral_continuous_radial_marginal zero_lt_one 0).symm
  have eq : (slab.map (read 0)) ⊗ₘ fromRadius = slab.map (fun x => (read 0 x,x)) :=
    compProd_map_condDistrib measurable_id.aemeasurable
  rw [←eq,←he]
  haveI : IsProbabilityMeasure (slab.map (read 1)) :=
    Measure.isProbabilityMeasure_map (mread 1).aemeasurable
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf ((mread 1).prodMap measurable_id),
      Measure.lintegral_compProd (f:=fun a => f (Prod.map (read 1) id a)) (mf.comp ((mread 1).prodMap measurable_id)),
      Measure.lintegral_compProd mf, lintegral_map mf.lintegral_kernel_prod_right' (mread 1)]
  rfl

private theorem invariant_slab : (slab ⊗ₘ nextSlab).map Prod.snd = slab := by
  have eq := congrArg Measure.snd joined
  simpa only [Measure.snd,Measure.map_map measurable_snd ((mread 1).prodMap measurable_id),
    Measure.map_map measurable_snd (show Measurable (fun x : H => (read 0 x,x)) from (mread 0).prodMk measurable_id),
    show Prod.snd ∘ (fun x : H => (read 0 x,x)) = id from rfl,Measure.map_id] using eq

private theorem matched_slab : ∀ᵐ p ∂slab ⊗ₘ nextSlab, read 1 p.1 = read 0 p.2 := by
  apply ae_of_ae_map (f:=Prod.map (read 1) id) ((mread 1).prodMap measurable_id).aemeasurable
    (p:=fun p => p.1 = read 0 p.2)
  rw [joined]
  exact (ae_map_iff (f:=fun x : H => (read 0 x,x))
    ((mread 0).prodMk measurable_id).aemeasurable
    (p:=fun p => p.1 = read 0 p.2) (measurableSet_eq_fun measurable_fst ((mread 0).comp measurable_snd))).mpr
    (.of_forall fun _ => rfl)

private abbrev Prefix (n : ℕ) := (i : Finset.Iic n) → H
private def lastSlab (n : ℕ) (p : Prefix n) : H := p ⟨n,Finset.mem_Iic.mpr le_rfl⟩
private theorem mlast (n : ℕ) : Measurable (lastSlab n) := measurable_pi_apply _

private def advancePrefix (n : ℕ) : Kernel (Prefix n) H :=
  nextSlab.comap (lastSlab n) (mlast n)

private instance prefix_markov (n : ℕ) : IsMarkovKernel (advancePrefix n) := by
  unfold advancePrefix
  infer_instance

private def initialSlabs : Measure (Prefix 0) :=
  slab.map (fun x _ => x)

private theorem ministart : Measurable (fun x : H => (fun _ => x : Prefix 0)) :=
  measurable_pi_lambda _ fun _ => measurable_id

/-- Joint probability law on the consecutive unit windows of the half-line. -/
def neutralWindowLaw : Measure (ℕ → H) :=
  Kernel.traj (X:=fun _ => H) advancePrefix 0 ∘ₘ initialSlabs

theorem neutral_window_probability : IsProbabilityMeasure neutralWindowLaw := by
  letI : IsProbabilityMeasure initialSlabs := Measure.isProbabilityMeasure_map ministart.aemeasurable
  unfold neutralWindowLaw
  infer_instance

private def prefixLaw (n : ℕ) : Measure (Prefix n) :=
  Kernel.partialTraj (X:=fun _ => H) advancePrefix 0 n ∘ₘ initialSlabs

private theorem prefix_marginal (n : ℕ) :
    neutralWindowLaw.map (frestrictLe n)=prefixLaw n := by
  rw [neutralWindowLaw,Measure.map_comp _ _ (measurable_frestrictLe n),Kernel.traj_map_frestrictLe]
  rfl

private def lastPair (n : ℕ) (p : Prefix (n+1)) : H × H :=
  (p ⟨n,Finset.mem_Iic.mpr n.le_succ⟩,lastSlab (n+1) p)
private theorem mlastPair (n : ℕ) : Measurable (lastPair n) := (measurable_pi_apply _).prodMk (mlast _)

private theorem prefix_pair (n : ℕ) :
    (prefixLaw (n+1)).map (lastPair n) = ((prefixLaw n).map (lastSlab n)) ⊗ₘ nextSlab := by
  let μ := prefixLaw n
  haveI : IsProbabilityMeasure initialSlabs := by
    exact Measure.isProbabilityMeasure_map ministart.aemeasurable
  haveI : IsProbabilityMeasure μ := by unfold μ prefixLaw; infer_instance
  haveI : IsProbabilityMeasure (μ.map (lastSlab n)) := Measure.isProbabilityMeasure_map (mlast n).aemeasurable
  have suc : prefixLaw (n+1)=Kernel.partialTraj (X:=fun _ => H) advancePrefix n (n+1) ∘ₘ μ := by
    rw [prefixLaw,Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),←Measure.comp_assoc]
    rfl
  change _ = (μ.map (lastSlab n)) ⊗ₘ nextSlab
  apply Measure.ext_of_lintegral
  intro f mf
  rw [suc,lintegral_map mf (mlastPair n),Measure.lintegral_bind (f:=fun p : Prefix (n+1) => f (lastPair n p))
    (Kernel.partialTraj ..).aemeasurable (mf.comp (mlastPair n)).aemeasurable,Measure.lintegral_compProd mf,
    lintegral_map mf.lintegral_kernel_prod_right' (mlast n)]
  apply lintegral_congr
  intro p
  let join := IicProdIoc (X:=fun _ => H) n (n+1)
  let singleton := MeasurableEquiv.piSingleton (X:=fun _ => H) n
  have ms := singleton.measurable
  have mj : Measurable join := measurable_IicProdIoc
  letI := Kernel.IsMarkovKernel.map (advancePrefix n) ms
  rw [Kernel.partialTraj_succ_self,Kernel.lintegral_map (g':=fun a : Prefix (n+1) => f (lastPair n a)) _ mj _ (mf.comp (mlastPair n)),
    Kernel.lintegral_id_prod (f:=fun q => f (lastPair n (join q))) ((mf.comp (mlastPair n)).comp mj),
    Kernel.lintegral_map (g':=fun b => f (lastPair n (join (p,b)))) _ ms _ (((mf.comp (mlastPair n)).comp mj).comp measurable_prodMk_left)]
  apply lintegral_congr
  intro x
  congr 1
  simp [lastPair,lastSlab,join,IicProdIoc,singleton,MeasurableEquiv.piSingleton]

private theorem last_marginal (n : ℕ) :
    (prefixLaw n).map (lastSlab n)=slab := by
  induction n with
  | zero =>
    rw [prefixLaw,Kernel.partialTraj_self]
    change (Kernel.id ∘ₘ initialSlabs).map (lastSlab 0)=_
    simp only [Measure.id_comp,initialSlabs,Measure.map_map (mlast 0) ministart]
    exact Measure.map_id
  | succ n ih =>
    have eqn := congrArg Measure.snd (prefix_pair n)
    rw [ih,Measure.snd,Measure.snd,invariant_slab,Measure.map_map measurable_snd (mlastPair n)] at eqn
    exact eqn

theorem neutral_window_marginal (n : ℕ) :
    neutralWindowLaw.map (fun x => x n) = neutralContinuousRadialLaw zero_lt_one := by
  change _ = slab
  rw [←last_marginal n,←prefix_marginal,
    Measure.map_map (mlast n) (measurable_frestrictLe _)]
  rfl

theorem neutral_window_matches : ∀ᵐ x ∂neutralWindowLaw, ∀ n, (x n).val 1 = (x (n+1)).val 0 := by
  apply ae_all_iff.mpr
  intro n
  let pair := fun x : NeutralWindows => (x n,x (n+1))
  have mp : Measurable pair := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have eqn : neutralWindowLaw.map pair = slab ⊗ₘ nextSlab := by
    rw [←last_marginal n,←prefix_pair,←prefix_marginal,
      Measure.map_map (mlastPair n) (measurable_frestrictLe _)]
    rfl
  apply ae_of_ae_map (f:=pair) mp.aemeasurable (p:=fun x => read 1 x.1=read 0 x.2)
  rw [eqn]
  exact matched_slab

end WindowChain
end UV.SeamResummed

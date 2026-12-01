import UV.NeutralTipRadialGrid
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! A single probability law for all dyadic refinements of the stationary
radial chain. The regular conditional law refines an entire grid, preserving
all of its old samples almost surely. -/
noncomputable section
namespace UV.OpticalPairVolume
open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped ENNReal Topology

def neutralDyadicGrid (T : ℝ) (n : ℕ) : Measure NeutralGrid :=
  neutralGridLaw (T/2^n) (2^n)

private theorem grid_prob {T : ℝ} (hT : 0<T) (n : ℕ) :
    IsProbabilityMeasure (neutralDyadicGrid T n) :=
  neutral_grid_probability (div_pos hT (by positivity)) _

theorem neutral_dyadic_grid_restrict {T : ℝ} (hT : 0<T) (n : ℕ) :
    (neutralDyadicGrid T (n+1)).map neutralGridEven=neutralDyadicGrid T n := by
  unfold neutralDyadicGrid
  rw [show 2^(n+1)=2*2^n by rw [pow_succ, Nat.mul_comm]]
  rw [neutral_grid_even_law (div_pos hT (by positivity))]
  congr 1
  rw [pow_succ]
  ring

private def refineGrid {T : ℝ} (hT : 0<T) (n : ℕ) : Kernel NeutralGrid NeutralGrid :=
  letI := grid_prob hT (n+1)
  condDistrib id neutralGridEven (neutralDyadicGrid T (n+1))

private instance refine_markov {T : ℝ} (hT : 0<T) (n : ℕ) : IsMarkovKernel (refineGrid hT n) := by
  unfold refineGrid
  infer_instance

private theorem refine_joint {T : ℝ} (hT : 0<T) (n : ℕ) :
    neutralDyadicGrid T n ⊗ₘ refineGrid hT n =
      (neutralDyadicGrid T (n+1)).map fun x => (neutralGridEven x,x) := by
  letI := grid_prob hT (n+1)
  rw [←neutral_dyadic_grid_restrict hT n]
  exact compProd_map_condDistrib measurable_id.aemeasurable

private abbrev Prefix (n : ℕ) := (i : Finset.Iic n) → NeutralGrid
private def lastGrid (n : ℕ) (p : Prefix n) : NeutralGrid := p ⟨n,Finset.mem_Iic.mpr le_rfl⟩
private theorem mlast (n : ℕ) : Measurable (lastGrid n) := measurable_pi_apply _

private def refinePrefix {T : ℝ} (hT : 0<T) (n : ℕ) : Kernel (Prefix n) NeutralGrid :=
  (refineGrid hT n).comap (lastGrid n) (mlast n)

private instance prefix_markov {T : ℝ} (hT : 0<T) (n : ℕ) : IsMarkovKernel (refinePrefix hT n) := by
  unfold refinePrefix
  infer_instance

private def initialGrids (T : ℝ) : Measure (Prefix 0) :=
  (neutralDyadicGrid T 0).map (fun x _ => x)

private theorem ministart : Measurable (fun x : NeutralGrid => (fun _ => x : Prefix 0)) :=
  measurable_pi_lambda _ fun _ => measurable_id

/-- Joint law of the radial samples on every dyadic mesh of the slab. -/
def neutralDyadicLaw {T : ℝ} (hT : 0<T) : Measure (ℕ → NeutralGrid) :=
  Kernel.traj (X:=fun _ => NeutralGrid) (refinePrefix hT) 0 ∘ₘ initialGrids T

theorem neutral_dyadic_probability {T : ℝ} (hT : 0<T) : IsProbabilityMeasure (neutralDyadicLaw hT) := by
  letI := grid_prob hT 0
  letI : IsProbabilityMeasure (initialGrids T) := Measure.isProbabilityMeasure_map ministart.aemeasurable
  unfold neutralDyadicLaw
  infer_instance

private def prefixLaw {T : ℝ} (hT : 0<T) (n : ℕ) : Measure (Prefix n) :=
  Kernel.partialTraj (X:=fun _ => NeutralGrid) (refinePrefix hT) 0 n ∘ₘ initialGrids T

private theorem prefix_marginal {T : ℝ} (hT : 0<T) (n : ℕ) :
    (neutralDyadicLaw hT).map (frestrictLe n)=prefixLaw hT n := by
  rw [neutralDyadicLaw,Measure.map_comp _ _ (measurable_frestrictLe n),Kernel.traj_map_frestrictLe]
  rfl

private def lastPair (n : ℕ) (p : Prefix (n+1)) : NeutralGrid × NeutralGrid :=
  (p ⟨n,Finset.mem_Iic.mpr n.le_succ⟩,lastGrid (n+1) p)
private theorem mlastPair (n : ℕ) : Measurable (lastPair n) := (measurable_pi_apply _).prodMk (mlast _)

private theorem prefix_pair {T : ℝ} (hT : 0<T) (n : ℕ) :
    (prefixLaw hT (n+1)).map (lastPair n) = ((prefixLaw hT n).map (lastGrid n)) ⊗ₘ refineGrid hT n := by
  let μ := prefixLaw hT n
  haveI : IsProbabilityMeasure (initialGrids T) := by
    letI := grid_prob hT 0
    exact Measure.isProbabilityMeasure_map ministart.aemeasurable
  haveI : IsProbabilityMeasure μ := by unfold μ prefixLaw; infer_instance
  haveI : IsProbabilityMeasure (μ.map (lastGrid n)) := Measure.isProbabilityMeasure_map (mlast n).aemeasurable
  have suc : prefixLaw hT (n+1)=Kernel.partialTraj (X:=fun _ => NeutralGrid) (refinePrefix hT) n (n+1) ∘ₘ μ := by
    rw [prefixLaw,Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),←Measure.comp_assoc]
    rfl
  change _ = (μ.map (lastGrid n)) ⊗ₘ refineGrid hT n
  apply Measure.ext_of_lintegral
  intro f mf
  rw [suc,lintegral_map mf (mlastPair n),Measure.lintegral_bind (f:=fun p : Prefix (n+1) => f (lastPair n p))
    (Kernel.partialTraj ..).aemeasurable (mf.comp (mlastPair n)).aemeasurable,Measure.lintegral_compProd mf,
    lintegral_map mf.lintegral_kernel_prod_right' (mlast n)]
  apply lintegral_congr
  intro p
  let join := IicProdIoc (X:=fun _ => NeutralGrid) n (n+1)
  let singleton := MeasurableEquiv.piSingleton (X:=fun _ => NeutralGrid) n
  have ms := singleton.measurable
  have mj : Measurable join := measurable_IicProdIoc
  letI := Kernel.IsMarkovKernel.map (refinePrefix hT n) ms
  rw [Kernel.partialTraj_succ_self,Kernel.lintegral_map (g':=fun a : Prefix (n+1) => f (lastPair n a)) _ mj _ (mf.comp (mlastPair n)),
    Kernel.lintegral_id_prod (f:=fun q => f (lastPair n (join q))) ((mf.comp (mlastPair n)).comp mj),
    Kernel.lintegral_map (g':=fun b => f (lastPair n (join (p,b)))) _ ms _ (((mf.comp (mlastPair n)).comp mj).comp measurable_prodMk_left)]
  apply lintegral_congr
  intro x
  congr 1
  simp [lastPair,lastGrid,join,IicProdIoc,singleton,MeasurableEquiv.piSingleton]

private theorem last_marginal {T : ℝ} (hT : 0<T) (n : ℕ) :
    (prefixLaw hT n).map (lastGrid n)=neutralDyadicGrid T n := by
  induction n with
  | zero =>
    rw [prefixLaw,Kernel.partialTraj_self]
    change (Kernel.id ∘ₘ initialGrids T).map (lastGrid 0)=_
    simp only [Measure.id_comp,initialGrids,Measure.map_map (mlast 0) ministart]
    exact Measure.map_id
  | succ n ih =>
    have eqn := congrArg Measure.snd (prefix_pair hT n)
    rw [ih,refine_joint hT] at eqn
    have m : Measurable (fun x : NeutralGrid => (neutralGridEven x,x)) := neutral_grid_even_measurable.prodMk measurable_id
    simpa only [Measure.snd,Measure.map_map measurable_snd (mlastPair n),
      Measure.map_map measurable_snd m,
      show Prod.snd ∘ (fun x : NeutralGrid => (neutralGridEven x,x))=id from rfl,Measure.map_id] using eqn

theorem neutral_dyadic_grid_law {T : ℝ} (hT : 0<T) (n : ℕ) :
    (neutralDyadicLaw hT).map (fun x => x n)=neutralDyadicGrid T n := by
  rw [←last_marginal hT n,←prefix_marginal,Measure.map_map (mlast n) (measurable_frestrictLe _)]
  rfl

/-- Simultaneous agreement on the common points of every dyadic mesh.
The exceptional set is shared by all levels and all grid coordinates. -/
theorem neutral_dyadic_nested {T : ℝ} (hT : 0<T) :
    ∀ᵐ x ∂neutralDyadicLaw hT, ∀ n, neutralGridEven (x (n+1))=x n := by
  apply ae_all_iff.mpr
  intro n
  let pair := fun x : ℕ → NeutralGrid => (x n,x (n+1))
  have mp : Measurable pair := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have eqn : (neutralDyadicLaw hT).map pair =
      (neutralDyadicGrid T (n+1)).map fun x => (neutralGridEven x,x) := by
    rw [←refine_joint hT,←last_marginal hT n,←prefix_pair,←prefix_marginal,
      Measure.map_map (mlastPair n) (measurable_frestrictLe _)]
    rfl
  apply ae_of_ae_map (f:=pair) mp.aemeasurable (p:=fun x => neutralGridEven x.2=x.1)
  rw [eqn]
  exact (ae_map_iff (f:=fun x : NeutralGrid => (neutralGridEven x,x))
    (neutral_grid_even_measurable.prodMk measurable_id).aemeasurable
    (p:=fun y => neutralGridEven y.2=y.1) (measurableSet_eq_fun (neutral_grid_even_measurable.comp measurable_snd) measurable_fst)).mpr (.of_forall fun _ => rfl)

end UV.OpticalPairVolume

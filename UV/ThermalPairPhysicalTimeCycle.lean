import UV.ContinueTwoBandFourierVertexProduct
import UV.ThermalPairRoutedCircle

/-! The full product Haar integral around a charged thermal cycle equals
the folded circle expression. Each physical time variable is integrated
once and the measure of the common time translation is one. -/
noncomputable section
open MeasureTheory AddCircle
open UV.SectorPlane.SlabKernel
namespace UV.ThermalPair.Graph
variable {β : ℝ} [Fact (0<β)]
local notation "μ" => (haarAddCircle (T:=β))
local notation "C" => (AddCircle β)

private structure CircleLine (β : ℝ) where
  f : AddCircle β → ℂ
  measurable : Measurable f
  cap : ℝ
  nonneg : 0≤cap
  bounded : ∀ x, ‖f x‖ ≤ cap

private def CircleLine.kernel (f : CircleLine β) : Bounded C :=
  ⟨fun x y => f.f (x-y),f.measurable.comp (measurable_fst.sub measurable_snd),f.cap,f.nonneg,
    fun _ _ => f.bounded _⟩

private theorem CircleLine.lp (f : CircleLine β) : MemLp f.f 2 μ :=
  MemLp.of_bound f.measurable.aestronglyMeasurable f.cap (.of_forall f.bounded)

private theorem diff_sew (f g : C→ℂ) (x y : C) :
    (∫ t, f (x-t)*g (t-y) ∂μ) = circleSew f g (x-y) := by
  rw [← integral_add_right_eq_self («μ»:=μ) (fun t => f (x-t)*g (t-y)) y]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [add_sub_cancel_right]
  congr 2
  abel

private theorem commute_sew (f g : C→ℂ) (x : C) :
    circleSew f g x = circleSew g f x := by
  unfold circleSew
  rw [← integral_sub_left_eq_self (fun t => f (x-t)*g t) μ x]
  simp [mul_comm]

private theorem open_word_fourier (n : ℕ) (K : Fin (n+2) → CircleLine β) :
    let w := fun j : ℤ => ∏ i, fourierCoeff (K i).f j
    Summable (fun j => ‖w j‖) ∧ ∀ x y : C,
      (kernelWord μ (n+1) (fun i => (K i).kernel)).val x y = ∑' j, w j * fourier j (x-y) := by
  intro w
  induction n with
  | zero =>
    have h := circle_sew_two (K 0).lp (K 1).lp
    have hw (j : ℤ) : w j = fourierCoeff (K 0).f j * fourierCoeff (K 1).f j := Fin.prod_univ_two _
    simp_rw [hw]
    refine ⟨h.1,fun x y => ?_⟩
    exact (diff_sew _ _ x y).trans (h.2 (x-y))
  | succ n ih =>
    let K' := fun i : Fin (n+2) => K i.succ
    let a := fun j : ℤ => ∏ i, fourierCoeff (K' i).f j
    obtain ⟨ha,hm⟩ := ih K'
    have e := circle_sew_series (a:=a) ha ((K 0).lp.integrable (by norm_num))
    have hw (j : ℤ) : w j = a j * fourierCoeff (K 0).f j := by
      unfold w a K'
      rw [Fin.prod_univ_succ,mul_comm]
    simp_rw [hw]
    refine ⟨e.1,fun x y => ?_⟩
    change (∫ t, (K 0).f (x-t) * (kernelWord μ (n+1) (fun i => (K' i).kernel)).val t y ∂μ) = _
    simp_rw [hm]
    exact ((diff_sew _ (fun z => ∑' j, a j * fourier j z) x y).trans
      (commute_sew _ _ (x-y))).trans (e.2 (x-y))

private theorem closed_word_fourier {n : ℕ} (K : Fin (n+2) → CircleLine β) :
    (∫ v : Fin (n+2)→C, ∏ j, (K j).f (v j-v (finRotate _ j)) ∂Measure.pi (fun _ => μ)) =
      ∑' j, ∏ i, fourierCoeff (K i).f j := by
  let f := fun v : Fin (n+2)→C => ∏ j, (K j).f (v j - v (finRotate _ j))
  have mf : Measurable f := Finset.measurable_prod _ fun i _ => (K i).measurable.comp
    ((measurable_pi_apply i).sub (measurable_pi_apply _))
  have hi : Integrable f (Measure.pi (fun _ => μ)) := Integrable.of_bound mf.aestronglyMeasurable
    (∏ i,(K i).cap) (.of_forall fun v => by
      dsimp only [f]; rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (K i).bounded _))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => C) 0
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) 0).symm
  have ev (w : C × (Fin (n+1) → C)) : e.symm w = Fin.cons w.1 w.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  change (∫ v,f v ∂_) = _
  rw [←mp.integral_comp' f]
  change (∫ v : C × (Fin (n+1)→C), f (e.symm v) ∂((haarAddCircle (T:=β)).prod (Measure.pi fun _ => μ))) = _
  rw [integral_prod (fun v : C × (Fin (n+1)→C) => f (e.symm v)) (mp.integrable_comp_of_integrable hi)]
  have inner (x : C) : (∫ z : Fin (n+1) → C, f (e.symm (x,z)) ∂Measure.pi (fun _ => μ)) =
      ∑' j, ∏ i, fourierCoeff (K i).f j := by
    have eq (z : Fin (n+1)→C) : f (e.symm (x,z)) = openProduct (fun i => (K i).kernel) x x z := by
      rw [ev]
      apply Finset.prod_congr rfl
      intro i _
      change (K i).f (_ - Fin.cons (α:=fun _ => C) x z (finRotate _ i)) = (K i).f (_ - Fin.snoc (α:=fun _ => C) z x i)
      congr 2
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    simp_rw [eq]
    rw [←kernel_word_position,(open_word_fourier n K).2 x x]
    simp
  change (∫ x, (∫ z, f (e.symm (x,z)) ∂_) ∂μ) = _
  simp_rw [inner]
  simp

private def routedBounded (l : ChargedRoute) (d u m : ℝ) (p : UV.SectorPlane.OrderedHopWinding) : CircleLine β := by
  have h := routed_circle_control (β:=β) l d u m p
  exact ⟨_,h.1,_,norm_nonneg _,h.2⟩

/-- One full normalized time circle for every physical vertex. Orientation
is the cyclic permutation in the physical edge product. -/
theorem charged_cycle_cube {n : ℕ} (l : Fin (n+2) → ChargedRoute) (d u m : ℝ)
    (p : UV.SectorPlane.OrderedHopWinding) :
    (∫ v : Fin (n+2)→C, ∏ i, (l i).circle d u m p (v i-v (finRotate _ i)) ∂Measure.pi (fun _ => μ)) =
    chargedCycleTime (β:=β) (l 0) (l 1) (fun j : Fin n => l ⟨j.val+2,by omega⟩) d u m p := by
  let K := fun i => routedBounded (β:=β) (l i) d u m p
  have h := closed_word_fourier K
  change (∫ v : Fin (n+2)→C, ∏ i, (K i).f (v i-v (finRotate _ i)) ∂_) = _
  rw [h]
  let tail := List.ofFn (fun j : Fin n => (K ⟨j.val+2,by omega⟩).f)
  have tailInt (k) (hk : k ∈ tail) : Integrable k μ := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hk
    exact (K _).lp.integrable (by norm_num)
  have hs := (circle_chain_fourier (K 0).lp (K 1).lp tail tailInt).2 0
  change _ = circleChain (K 0).f (K 1).f tail 0
  rw [hs]
  apply tsum_congr
  intro j
  simp only [chainCoeff,tail,List.map_ofFn,List.prod_ofFn,Function.comp_apply,fourier_eval_zero,mul_one]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  rw [←mul_assoc]
  have h : (0 : Fin (n+1)).succ = (1 : Fin (n+2)) := by ext; simp
  rw [h]
  apply congrArg (fun z : ℂ => (fourierCoeff (K 0).f j * fourierCoeff (K 1).f j) * z)
  apply Finset.prod_congr rfl
  intro i _
  have e : i.succ.succ = (⟨i.val+2,by omega⟩ : Fin (n+2)) := Fin.ext (by simp)
  rw [e]

end UV.ThermalPair.Graph

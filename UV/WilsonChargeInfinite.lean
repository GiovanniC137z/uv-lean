import UV.WilsonChargeDetLimit
import UV.WilsonChargeOperatorBound

/-! Removal of the charged Fourier cutoff for the mode-mixing Wilson
operator at the physical visit coefficient. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Topology

private abbrev Slot := Fin 4×TorusMode
private abbrev M := normalizedTorusVolume
def spinBox (s : Finset TorusMode) : Finset Slot := univ ×ˢ s

private theorem spin_sum {E : Type*} [AddCommMonoid E] (s : Finset TorusMode) (f : Slot→E) :
    (∑ i : Fin 4×s, f (i.1,i.2.val)) = ∑ q ∈ spinBox s,f q := by
  rw [spinBox,sum_product,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_coe_sort s (fun k => f (i,k))

theorem spin_exhaust : Tendsto spinBox atTop atTop := by
  apply Monotone.tendsto_atTop_atTop
  · intro s t h; exact product_subset_product (Subset.rfl) h
  · intro s; refine ⟨s.image Prod.snd,?_⟩
    intro q hq; exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hq⟩

def spinBoxEquiv (s : Finset TorusMode) : Fin 4×s ≃ spinBox s where
  toFun := fun i => ⟨(i.1,i.2.val),mem_product.mpr ⟨mem_univ _,i.2.2⟩⟩
  invFun := fun j => (j.1.1,⟨j.1.2,(mem_product.mp j.2).2⟩)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem spin_det (A : Slot→Slot→ℂ) (s : Finset TorusMode) :
    sectionDet A (spinBox s) =
      regularizedDet (fun i j : Fin 4×s => A (i.1,(i.2:TorusMode)) (j.1,(j.2:TorusMode))) := by
  let E := spinBoxEquiv s
  let B := fourierSection A (spinBox s)
  have id : (1+B).submatrix E E=1+B.submatrix E E := by
    simp [Matrix.submatrix_add,Matrix.submatrix_one_equiv]
  have det := det_submatrix_equiv_self E (1+B)
  rw [id] at det
  have tr : (B.submatrix E E).trace=B.trace := E.sum_comp (fun i => B i i)
  exact congrArg₂ (·*·) det.symm (congrArg (fun z : ℂ => Complex.exp (-z)) tr.symm)

/-- Restricting a full Fourier-spin exhaustion to all four spin slots at
each retained momentum preserves a limit of regularized determinants. -/
theorem spin_section_limit (A : Slot→Slot→ℂ) {z : ℂ} (hz : Tendsto (sectionDet A) atTop (𝓝 z)) :
    Tendsto (fun s : Finset TorusMode => regularizedDet
      (fun i j : Fin 4×s => A (i.1,(i.2:TorusMode)) (j.1,(j.2:TorusMode)))) atTop (𝓝 z) :=
  (hz.comp spin_exhaust).congr (fun s => spin_det A s)

def spinCut (A : Slot→Slot→ℂ) (s : Finset TorusMode) : Matrix (Fin 4×s) (Fin 4×s) ℂ :=
  fun i j => A (i.1,(i.2:TorusMode)) (j.1,(j.2:TorusMode))

theorem spin_double_sum {E : Type*} [AddCommMonoid E] (f : Slot×Slot→E) (s : Finset TorusMode) :
    (∑ i : Fin 4×s,∑ j : Fin 4×s, f ((i.1,i.2.val),(j.1,j.2.val))) = ∑ q ∈ spinBox s ×ˢ spinBox s,f q := by
  rw [sum_product,←spin_sum]
  exact sum_congr rfl fun i _ => spin_sum s (fun j => f ((i.1,i.2.val),j))

theorem spin_double_limit {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (f : Slot×Slot→E)
    (hs : Summable f) : Tendsto (fun s : Finset TorusMode =>
      ∑ i : Fin 4×s,∑ j : Fin 4×s, f ((i.1,i.2.val),(j.1,j.2.val))) atTop (𝓝 (∑' q,f q)) := by
  have cofinal : Tendsto (fun s : Finset Slot => s ×ˢ s) atTop atTop :=
    Monotone.tendsto_atTop_atTop (fun s t sub => product_subset_product sub sub) (fun t =>
      ⟨t.image Prod.fst ∪ t.image Prod.snd,fun q hq => mem_product.mpr
        ⟨mem_union_left _ (mem_image_of_mem _ hq),mem_union_right _ (mem_image_of_mem _ hq)⟩⟩)
  exact (hs.hasSum.comp (cofinal.comp spin_exhaust)).congr fun s => (spin_double_sum f s).symm

theorem spin_square_of_cutoff (A : Slot→Slot→ℂ) (B : ℝ) (cut : ∀ s,squareSum (spinCut A s)≤B) :
    let f := fun q : Slot×Slot => ‖A q.1 q.2‖^2
    Summable f ∧ ∑' q,f q≤B := by
  intro f
  have bb (s : Finset TorusMode) : ∑ q ∈ (spinBox s) ×ˢ (spinBox s), f q ≤ B := by
    have b := cut s
    change (∑ i : Fin 4×s, ∑ j : Fin 4×s, f ((i.1,i.2.val),(j.1,j.2.val))) ≤ _ at b
    rwa [←spin_double_sum f s]
  have bound (v : Finset (Slot×Slot)) : ∑ q ∈ v, f q ≤ B := by
    let s := v.image (fun q => q.1.2) ∪ v.image (fun q => q.2.2)
    have contained : v⊆spinBox s ×ˢ spinBox s := by
      intro q hq
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_union_left _ (mem_image_of_mem (fun z : Slot×Slot => z.1.2) hq)⟩,
        mem_product.mpr ⟨mem_univ _,mem_union_right _ (mem_image_of_mem (fun z : Slot×Slot => z.2.2) hq)⟩⟩
    exact (sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => sq_nonneg _)).trans (bb s)
  have hs := summable_of_sum_le (f:=f) (fun _ => sq_nonneg _) bound
  exact ⟨hs,hs.tsum_le_of_sum_le bound⟩
variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hlen : ∀ j,1≤h j)
  {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
  (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M)
  (rev : ∀ j x, X j false x = -X j true (x-wilsonAxisDisplacement j (h j)))

include hm hw hlen rev in
/-- The full mode-mixing matrix of the measured Wilson interval is
square summable. The bound is independent of the interval sample. -/
theorem physical_infinite_square (e : ℝ) :
    let A := sectionMark id m w h meas mom 0 e
    let f := fun q : Slot×Slot => ‖A q.1 q.2‖^2
    Summable f ∧ ∑' q,f q ≤ physicalBudget m w := by
  intro A f
  exact spin_square_of_cutoff A (physicalBudget m w) fun s =>
    physical_square_budget (fun k : s => k.val) Subtype.val_injective hm hw h hlen meas mom rev e

include hm hw hlen rev in
/-- At arbitrary real charge the actual physical determinant has a common
Galerkin limit under every reciprocal-lattice exhaustion, with the
unchanged displaced first trace. This is the unrestricted determinant
limit before integrating the geometry and photon samples. -/
theorem physical_det_limit (e g : ℝ) :
    let A := fun s : Finset TorusMode => sectionMark (fun k : s => k.val) m w h meas mom 0 e
    let a₁ := wilsonFirstWeight m w h (fun j b x => phaseMark 0 e (X j b x))
    ∃ z : ℂ, Tendsto (fun s => Complex.exp ((g:ℂ)*a₁)*regularizedDet ((g:ℂ) • A s)) atTop
      (𝓝 (Complex.exp ((g:ℂ)*a₁)*z)) ∧ ‖z‖≤ Real.exp (g^2*physicalBudget m w/2) := by
  intro A a₁
  let F := sectionMark id m w h meas mom 0 e
  let G := fun i j => (g:ℂ)*F i j
  have ⟨hs,bound⟩ := physical_infinite_square hm hw h hlen meas mom rev e
  have eq (q : Slot×Slot) : ‖G q.1 q.2‖^2=g^2*‖F q.1 q.2‖^2 := by
    simp [G,mul_pow,Real.norm_eq_abs]
  have hG : Summable (fun q : Slot×Slot => ‖G q.1 q.2‖^2) := (hs.mul_left (g^2)).congr (fun q => (eq q).symm)
  obtain ⟨z,hz,hbound⟩ := unrestricted_det_limit G hG
  refine ⟨z,(spin_section_limit G hz).const_mul _,hbound.trans ?_⟩
  apply Real.exp_le_exp.mpr
  simp_rw [eq,tsum_mul_left]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound (sq_nonneg _)) (by norm_num)

end UV.WilsonCharge

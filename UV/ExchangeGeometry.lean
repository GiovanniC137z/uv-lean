import UV.ExchangeLatticeBox

/-! A positive-volume set of contractible quadrilaterals in the three
independent spatial lifts. The short reciprocal-lattice dimension follows
the first edge as that edge moves throughout the set. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set Filter MeasureTheory UV.SectorPlane UV.NeutralTipMaxwell
open scoped RealInnerProductSpace Topology

abbrev ExchangeShape := Fin 3 → Spatial

def exchangeEdges (y : ExchangeShape) : Fin 4→Spatial :=
  ![y 0,y 1,y 2,-(y 0+y 1+y 2)]

def exchangeStarts (y : ExchangeShape) : Fin 4→Spatial :=
  ![0,y 0,y 0+y 1,y 0+y 1+y 2]

theorem exchange_closure (y : ExchangeShape) : ∑ i,exchangeEdges y i=0 := by
  simp [Fin.sum_univ_four,exchangeEdges]; abel

/-- The signed integral of the first coordinate against the second along
the closed polygon in the rescaled spatial chart. -/
def exchangeArea (y : ExchangeShape) :=
  ∑ i,(exchangeEdges y i 1)*(exchangeStarts y i 0+exchangeEdges y i 0/2)

def exchangeWindow : Set ExchangeShape := {y |
  3/4<y 0 0 ∧ y 0 0<2 ∧ |y 0 1|<1/256 ∧ |y 0 2|<1/256 ∧
  (∀ i j, |exchangeEdges y i j|<3) ∧
  (∀ i : Fin 4,i≠0 → 3/4 < |exchangeEdges y i 1|) ∧ 1<exchangeArea y}

private theorem edge_coord (i : Fin 4) (j : Fin 3) :
    Continuous (fun y : ExchangeShape => exchangeEdges y i j) := by
  fin_cases i
  · change Continuous (fun y : ExchangeShape => y 0 j); fun_prop
  · change Continuous (fun y : ExchangeShape => y 1 j); fun_prop
  · change Continuous (fun y : ExchangeShape => y 2 j); fun_prop
  · change Continuous (fun y : ExchangeShape => -(y 0 j+y 1 j+y 2 j)); fun_prop

private theorem start_coord (i : Fin 4) (j : Fin 3) :
    Continuous (fun y : ExchangeShape => exchangeStarts y i j) := by
  fin_cases i
  · exact continuous_const
  · change Continuous (fun y : ExchangeShape => y 0 j); fun_prop
  · change Continuous (fun y : ExchangeShape => y 0 j+y 1 j); fun_prop
  · change Continuous (fun y : ExchangeShape => y 0 j+y 1 j+y 2 j); fun_prop

theorem exchange_window_positive : IsOpen exchangeWindow ∧ 0<volume exchangeWindow := by
  have area : Continuous exchangeArea := by
    unfold exchangeArea; exact continuous_finset_sum _ fun i _ =>
      (edge_coord i 1).mul ((start_coord i 0).add ((edge_coord i 0).div_const 2))
  have op : IsOpen exchangeWindow := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨h₀,h₁,h₂,h₃,he,ho,ha⟩ := hy
    have c (i : Fin 3) : Continuous (fun y : ExchangeShape => y 0 i) := by fun_prop
    have e := eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (isOpen_lt (edge_coord i j).abs continuous_const).mem_nhds (he i j)
    have o : ∀ᶠ v in 𝓝 y,∀ i : Fin 4,i≠0 → 3/4 < |exchangeEdges v i 1| := by
      apply eventually_all.mpr; intro i
      by_cases hz : i=0
      · exact Eventually.of_forall fun _ ne => (ne hz).elim
      have ev : ∀ᶠ v in 𝓝 y,3/4 < |exchangeEdges v i 1| := (isOpen_lt continuous_const (edge_coord i 1).abs).mem_nhds (ho i hz)
      exact ev.mono fun _ h _ => h
    filter_upwards [(isOpen_lt continuous_const (c 0)).mem_nhds h₀,
      (isOpen_lt (c 0) continuous_const).mem_nhds h₁,(isOpen_lt (c 1).abs continuous_const).mem_nhds h₂,
      (isOpen_lt (c 2).abs continuous_const).mem_nhds h₃,e,o,(isOpen_lt continuous_const area).mem_nhds ha]
      with v h₀ h₁ h₂ h₃ he ho ha using ⟨h₀,h₁,h₂,h₃,he,ho,ha⟩
  refine ⟨op,op.measure_pos volume ?_⟩
  let y : ExchangeShape := ![WithLp.toLp 2 ![1,0,0],WithLp.toLp 2 ![0,1,0],WithLp.toLp 2 ![-2,1,0]]
  refine ⟨y,?_⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨by norm_num [y,Matrix.cons_val_two],by norm_num [y,Matrix.cons_val_two],by norm_num [y,Matrix.cons_val_two],by norm_num [y,Matrix.cons_val_two],?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [exchangeEdges,y,Matrix.cons_val_two,Matrix.cons_val_three]
  · intro i ne; fin_cases i <;> norm_num [exchangeEdges,y,Matrix.cons_val_two,Matrix.cons_val_three] at *
  · norm_num [exchangeArea,exchangeStarts,exchangeEdges,Fin.sum_univ_four,y,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem inner_three (p z : Spatial) : ⟪p,z⟫=p 0*z 0+p 1*z 1+p 2*z 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,mul_comm]

private theorem norm_three (p : Spatial) : ‖p‖^2=(p 0)^2+(p 1)^2+(p 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs]

theorem exchange_length_bound {y : ExchangeShape} (hy : y∈exchangeWindow) (i : Fin 4) :
    ‖exchangeEdges y i‖≤6 := by
  have h (j) := pow_le_pow_left₀ (abs_nonneg _) (hy.2.2.2.2.1 i j).le 2
  simp only [sq_abs] at h
  nlinarith only [norm_three (exchangeEdges y i),h 0,h 1,h 2,norm_nonneg (exchangeEdges y i)]

private def center (v : Spatial) (a b : ℝ) := -(a*v 1+b*v 2)/v 0

/-- In scaled momentum q = r p the long dimensions are fixed, and the
short dimension is √r/64. Translating its center makes the first phase small
on the whole quadrilateral window. -/
private theorem box_geometry {y : ExchangeShape} (hy : y∈exchangeWindow)
    {s : ℝ} (hs : 0<s) (hs₁ : s≤1) (q : Spatial)
    (h₀ : q 0∈Icc (center (y 0) (q 1) (q 2)) (center (y 0) (q 1) (q 2)+s/64))
    (h₁ : q 1∈Icc (5/4:ℝ) (3/2)) (h₂ : q 2∈Icc (0:ℝ) (1/64)) :
    1<‖q‖ ∧ ‖q‖≤2 ∧ |⟪q,y 0⟫|≤s/4 ∧ ∀ i : Fin 4,i≠0 → 1/2≤|⟪q,exchangeEdges y i⟫| := by
  obtain ⟨ya,yb,yc,yd,coords,others,_⟩ := hy
  let c := center (y 0) (q 1) (q 2)
  have yPos : 0<y 0 0 := by linarith
  have r₁ : |q 1|≤3/2 := by rw [abs_of_nonneg (by linarith [h₁.1])]; exact h₁.2
  have r₂ : |q 2|≤1/64 := by rw [abs_of_nonneg h₂.1]; exact h₂.2
  have small : |c|≤1/32 := by
    rw [show |c|=|q 1*y 0 1+q 2*y 0 2|/y 0 0 by simp only [c,center,abs_div,abs_neg,abs_of_pos yPos]]
    rw [div_le_iff₀ yPos]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    nlinarith only [ya,mul_le_mul r₁ yc.le (abs_nonneg _) (by norm_num : (0:ℝ)≤3/2),
      mul_le_mul r₂ yd.le (abs_nonneg _) (by norm_num : (0:ℝ)≤1/64)]
  have xlo : c≤q 0 := h₀.1
  have xhi : q 0≤c+s/64 := h₀.2
  have r₀ : |q 0|≤1/16 := abs_le.mpr ⟨by linarith [(abs_le.mp small).1],by linarith [(abs_le.mp small).2]⟩
  have ns := PiLp.norm_apply_le q (1:Fin 3)
  rw [Real.norm_of_nonneg (by linarith [h₁.1])] at ns
  refine ⟨by linarith [h₁.1],?_,?_,?_⟩
  · have h (v C : ℝ) (m : |v|≤C) : v^2≤C^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) m 2
    nlinarith only [norm_three q,h _ _ r₀,h _ _ r₁,h _ _ r₂,norm_nonneg q]
  · have eqn : ⟪q,y 0⟫=(q 0-c)*y 0 0 := by rw [inner_three]; dsimp [c,center]; field_simp; ring
    rw [eqn,abs_mul,abs_of_nonneg (sub_nonneg.mpr xlo),abs_of_pos yPos]
    nlinarith only [mul_le_mul (show q 0-c≤s/64 by linarith) yb.le yPos.le (by positivity : 0≤s/64),hs]
  · intro i hi
    let v := exchangeEdges y i
    have err₀ : |q 0*v 0|≤(1/16)*3 := by rw [abs_mul]; exact mul_le_mul r₀ (coords i 0).le (abs_nonneg _) (by norm_num)
    have err₂ : |q 2*v 2|≤(1/64)*3 := by rw [abs_mul]; exact mul_le_mul r₂ (coords i 2).le (abs_nonneg _) (by norm_num)
    have main : (5/4)*(3/4)≤|q 1*v 1| := by
      rw [abs_mul,abs_of_nonneg (by linarith [h₁.1] : 0≤q 1)]
      exact mul_le_mul h₁.1 (others i hi).le (by norm_num) (by linarith [h₁.1])
    have full : q 1*v 1=⟪q,v⟫-(q 0*v 0+q 2*v 2) := by rw [inner_three]; ring
    have tri := norm_sub_le ⟪q,v⟫ (q 0*v 0+q 2*v 2)
    simp only [Real.norm_eq_abs] at tri
    rw [←full] at tri
    linarith only [tri,abs_add_le (q 0*v 0) (q 2*v 2),err₀,err₂,main]

end UV.ClosedReturn

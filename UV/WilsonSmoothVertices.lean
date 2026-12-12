import UV.WilsonSmoothSeries

/-! The marked vertices are finite spin and orientation choices.
The displaced linear trace is kept separate from the crossed loop. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal Matrix.Norms.L2Operator
open private UV.WilsonCharge.scalar_marginal from UV.WilsonPhotonAveragedWick

abbrev h (y : PreparedSample) := lengths y.1
abbrev X (L : Law) := preparedInterval L.Z

theorem box (y : PreparedSample) (j : Fin 4) : h y j ∈ Set.Icc (1:ℝ) 2 := (y.1.2 j).property
theorem lo (y : PreparedSample) (j : Fin 4) : 1 ≤ h y j := (box y j).1

variable (L : Law)
def Good (L : Law) (y : PreparedSample) := ∀ j b (p : ℕ),
  MemLp (fun x => |X L y j b x|^p) 2 normalizedTorusVolume
theorem meas (y : PreparedSample) (j b) : Measurable (X L y j b) :=
  (prepared_interval_measurable L.hZ j b).comp (measurable_const.prodMk measurable_id)
theorem rev (y : PreparedSample) (j x) :
    X L y j false x= -X L y j true (x-wilsonAxisDisplacement j (h y j)) := by
  simp [X,h,lengths,preparedInterval,preparedSlot]
theorem good : ∀ᵐ y ∂L.μ,Good L y :=
  (prepared_spatial_moments L.hd L.η L.hZ (UV.WilsonCharge.scalar_marginal L.field)).2

theorem size_moments (q : ℕ) : Moments L (fun y => markSize (X L y) q) :=
  fun p => mixed_spatial_budget (μ:=L.μ) (X:=X L)
    (prepared_spatial_moments L.hd L.η L.hZ (UV.WilsonCharge.scalar_marginal L.field)).1 q p

def vertex (m w : ℝ) (i k : Slot) : ℕ → Poly
  | 0 => Poly.constant 0
  | n+1 =>
    { choices := SpinHopChoice, row := fun c =>
        { V := Unit, weight := fun g => visitSpinEntry m w (lengths g) i k c,
          vertex := fun _ => ⟨i.2,k.2,c.2.1,c.2.2,n+1,Nat.succ_pos n⟩ } }

variable {m w : ℝ} (hm : 0<m) (hw : 0≤w)
include hm hw in
theorem vertex_regular (i k : Slot) (q : ℕ) : (vertex m w i k q).regular := by
  cases q with
  | zero => exact Poly.regular.const 0
  | succ n =>
    intro c
    exact ⟨visit_spin_measurable m w (h:=lengths) (fun j => by unfold lengths; fun_prop) i k c,
      _,fun g => visit_spin_bound hm hw g i k c⟩

include hm hw in
theorem vertex_read (i k : Slot) (q : ℕ) (y : PreparedSample) (a : Good L y) :
    (vertex m w i k q).read L.Z y =
      matrixEntry (dressedMark hm hw (h y) (lo y) (meas L y) a q 0) i k := by
  cases q with
  | zero => simp [vertex,Poly.constant_read,dressedMark,matrixEntry]
  | succ n =>
    rw [sample_dressed_mark_entry,dressed_entry_spin_resolution hm hw _ _ (Nat.succ_ne_zero n)]
    simp only [vertex,Poly.read,Row.read,Fintype.prod_unique]
    rfl

def leading (m w : ℝ) : ℕ → Poly
  | 0 => Poly.constant 0
  | n+1 =>
    { choices := Fin 4 × Bool, row := fun c =>
      { V := Unit, weight := fun g => ((-2*w*wilsonDisplacedKernel (lengths g c.1)/(m+4*w) : ℝ):ℂ),
        vertex := fun _ => ⟨0,0,c.1,c.2,n+1,Nat.succ_pos n⟩ } }

theorem leading_regular (m w : ℝ) (q : ℕ) : (leading m w q).regular := by
  cases q with
  | zero => exact Poly.regular.const 0
  | succ n =>
    intro c
    obtain ⟨C,cap⟩ := wilson_displaced_bounded
    have me : Measurable (fun g => wilsonDisplacedKernel (lengths g c.1)) :=
      wilson_displaced_measurable.comp (by unfold lengths; fun_prop)
    change Bounded (fun g => ((-2*w*wilsonDisplacedKernel (lengths g c.1)/(m+4*w) : ℝ):ℂ))
    refine ⟨by fun_prop, ‖(-2*w:ℝ)‖*C/‖m+4*w‖,fun g => ?_⟩
    rw [Complex.norm_real,norm_div,norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cap _ (g.2 c.1).property) (norm_nonneg _)) (norm_nonneg _)

private theorem zero_hop (j : Fin 4) (a : ℝ) (F : Torus→ℂ) :
    sampleHop 0 0 j a F=∫ x,F x ∂normalizedTorusVolume := by
  simp [sampleHop,torusCharacter]

theorem leading_read (m w : ℝ) (q : ℕ) (y : PreparedSample) :
    (leading m w q).read L.Z y =
      chargeTraceMark m w 1 (h y) (X L y) q 0 - if q=0 then chargeTraceMark m w 1 (h y) (X L y) 0 0 else 0 := by
  cases q with
  | zero => simp [leading,Poly.constant_read]
  | succ n =>
    simp only [leading,Poly.read,Row.read,Fintype.prod_unique,Vertex.read,zero_hop,
      chargeTraceMark,wilsonFirstWeight,Nat.succ_ne_zero,if_false,sub_zero,Complex.ofReal_one,one_mul,
      Fintype.sum_prod_type,Fintype.sum_bool,mul_add]

theorem leading_sound (m w : ℝ) (q : ℕ) :
    Series.sound L (Series.single (leading m w q)) ((leading m w q).read L.Z) := by
  obtain ⟨C,hC,b⟩ := mark_norm_budget m w 1
  apply Series.sound.single (leading_regular m w q) ((Moments.const L C).mul (size_moments L q))
  filter_upwards [good L] with y a
  rw [leading_read]
  by_cases hq : q=0
  · simp only [hq,if_true,sub_self,norm_zero,Pi.mul_apply]
    exact mul_nonneg hC (mark_size_pos _ _)
  rw [if_neg hq,sub_zero]
  exact (le_max_left _ _).trans (b _ (box y) (meas L y) a q 0)

abbrev A (L : Law) (m w : ℝ) (y : PreparedSample) (a : Good L y) :=
  chargeKernelMark m w 1 (h y) (meas L y) a 0 0
abbrev D (L : Law) (y : PreparedSample) (a : Good L y) (q : ℕ) :=
  dressedMark hm hw (h y) (lo y) (meas L y) a q 0

theorem D_cap (q : ℕ) : ∃ b, Moments L b ∧ ∀ y (a : Good L y), ‖D hm hw L y a q‖ ≤ b y := by
  obtain ⟨C,_,est⟩ := dressed_uniform_marks hm hw
  refine ⟨fun y => C*(16+∑ i∈range (q+1),markSize (X L y) i),fun p => ?_,fun y a =>
    est _ (box y) (meas L y) a q q le_rfl 0⟩
  exact ((memLp_const (16:ℝ)).add (memLp_finset_sum _ (fun i _ => size_moments L i p))).const_mul _

theorem A_cap (m w : ℝ) : ∃ b, Moments L b ∧ ∀ y (a : Good L y), ‖A L m w y a‖ ≤ b y := by
  obtain ⟨C,_,b⟩ := mark_norm_budget m w 1
  exact ⟨_, (Moments.const L C).mul (size_moments L 0),fun y a =>
    (le_max_right _ _).trans (b _ (box y) (meas L y) a 0 0)⟩

def freeSection (m w : ℝ) (i k : Slot) (g : WilsonGeometry) :=
  sampleSection id m w (lengths g) (fun _ _ _ => 1) i k

include hw in
theorem freeSection_bounded (m : ℝ) (i k : Slot) : Bounded (freeSection m w i k) := by
  refine ⟨sample_section_measurable id m w (h:=lengths) (fun _ => by unfold lengths; fun_prop)
    (fun _ _ => measurable_const) i k,‖(wilsonPrincipal m w i.2:ℂ)⁻¹‖*(4*(1+w)),?_⟩
  intro g
  rw [freeSection,sample_free_section id Function.injective_id,Matrix.blockDiagonal_apply]
  split
  · apply (wilson_matrix_entry_le_opnorm ..).trans
    rw [referenceHop,norm_smul]
    exact mul_le_mul_of_nonneg_left (wilson_raw_hop_norm hw _ _ (fun j => (g.2 j).property.1)) (norm_nonneg _)
  · rw [norm_zero]; positivity

theorem freeSection_read (m w : ℝ) (i k : Slot) (y : PreparedSample) (a : Good L y) :
    freeSection m w i k y.1 = matrixEntry (A L m w y a) i k := by
  have zero : (fun j b x => phaseMark 0 0 (X L y j b x)) = fun _ _ _ => 1 := by
    funext j b x; simp [phaseMark]
  rw [freeSection,←zero,sample_section_mark id m w _ (meas L y) a]
  simp only [A,chargeKernelMark,Complex.ofReal_one,one_smul]
  exact (full_mark_entry _ _ _ _ i k).symm

end UV.WilsonCharge.Bare

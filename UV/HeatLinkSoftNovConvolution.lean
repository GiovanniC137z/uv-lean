import UV.HeatLinkSoftNovAnchor
import UV.HeatLinkSoftNovKernel
import UV.HeatLinkSpinTransform
import UV.ContinueNormalCircleWord

/-! Continuum marked diagonal convolutions. The last marked step closes
the walk. Every other displacement is independently integrated, and a
collapsed identity step has zero displacement. Finite prefix subsets
specify the actual endpoints at which each straight link is marked. -/
noncomputable section
namespace UV.HeatLinkMarks
open MeasureTheory Real Set UV.SectorPlane
open scoped Matrix.Norms.L2Operator

local instance softConvolutionMatrixMeasurable : MeasurableSpace DiracMatrix := borel _
local instance softConvolutionMatrixBorel : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem anchored_measurable {Z : Type*} [MeasurableSpace Z] (a e : ℝ) (u : UnitVector OSFourSpace)
    (p x : OSFourSpace) {y z : Z→OSFourSpace} (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun s => anchoredLink a e u p x (y s) (z s)) := by
  unfold anchoredLink
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply Measurable.mul _ _
  · apply measurable_const.mul
    apply Complex.continuous_ofReal.measurable.comp
    exact measurable_const.mul ((innerSL ℝ u.val).continuous.measurable.comp (hz.sub hy))
  · let F := fun t : Z×ℝ => if ‖p‖≤1 then
        thinPlaneWave p (y t.1+t.2 • (z t.1-y t.1))-thinPlaneWave p x else
        thinPlaneWave p (y t.1+t.2 • (z t.1-y t.1))
    have hF : Measurable F := by
      have h : Measurable (fun t : Z×ℝ => thinPlaneWave p (y t.1+t.2 • (z t.1-y t.1))) :=
        (show Continuous (thinPlaneWave p) by unfold thinPlaneWave; fun_prop).measurable.comp
          ((hy.comp measurable_fst).add (measurable_snd.smul ((hz.sub hy).comp measurable_fst)))
      dsimp [F]
      split_ifs <;> first | exact h.sub_const _ | exact h
    exact (hF.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) 1))).measurable

private theorem one_add_sum_le_prod {ι : Type*} [Fintype ι] (x : ι→ℝ) (hx : ∀i, 0≤x i) :
    1+∑ i,x i ≤ ∏ i,(1+x i) := by
  classical
  have aux (s : Finset ι) : 1+∑ i∈s,x i ≤ ∏ i∈s,(1+x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi]
      have h := mul_le_mul_of_nonneg_left ih (show 0≤1+x i by linarith [hx i])
      nlinarith only [h,mul_nonneg (hx i) (Finset.sum_nonneg (s:=s) fun j _ => hx j)]
  exact aux _

variable {n r : ℕ}
def diagonalValue (A : OSFourSpace→DiracMatrix) (K : Fin n→OSFourSpace→DiracMatrix)
    (a e : ℝ) (u : Fin r→UnitVector OSFourSpace) (p : Fin r→OSFourSpace)
    (s t : Fin r→Finset (Fin n)) (q : Fin n→OSFourSpace) : ℂ :=
  (A (-(∑ i,q i)) * normalOrderedWord (fun i => K i (q i))).trace *
    ∏ j,anchoredLink a e (u j) (p j) 0 (∑ i∈s j,q i) (∑ i∈t j,q i)

/-- The coefficient of the matrix-valued, closure-constrained ordered
word is controlled by one bounded anchor and one weighted integral per
remaining step. Repeated marks and every finite contact are allowed. -/
theorem diagonal_convolution_bound (A : OSFourSpace→DiracMatrix) (K : Fin n→OSFourSpace→DiracMatrix)
    (a e : ℝ) (u : Fin r→UnitVector OSFourSpace) (p : Fin r→OSFourSpace)
    (s t : Fin r→Finset (Fin n)) (hmA : Measurable A) (hmK : ∀i,Measurable (K i))
    {B : ℝ} (hB : 0≤B) (hA : ∀z, ‖A z‖≤B)
    (hK : ∀i,Integrable (fun z => (1+‖z‖)^(2*r)*‖K i z‖)) :
    let F := diagonalValue A K a e u p s t
    let c := 4*B*|e|^r*(∏ j,softLeg a (p j))*4^r
    Integrable F ∧ (∫ q,‖F q‖) ≤ c*∏ i,∫ z,(1+‖z‖)^(2*r)*‖K i z‖ := by
  intro F c
  let f := fun i (z : OSFourSpace) => (1+‖z‖)^(2*r)*‖K i z‖
  have hm (S : Finset (Fin n)) : Measurable (fun q : Fin n→OSFourSpace => ∑ i∈S,q i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have word (L : List (Fin n)) : Measurable (fun q : Fin n→OSFourSpace => (L.map (fun i => K i (q i))).prod) := by
    induction L with
    | nil => exact measurable_const
    | cons i L ih => exact ((hmK i).comp (measurable_pi_apply i)).mul ih
  have hmW : Measurable (fun q : Fin n→OSFourSpace => normalOrderedWord (fun i => K i (q i))) := by
    simpa only [normalOrderedWord,List.map_ofFn,Function.comp_def] using word (List.ofFn fun i : Fin n => i)
  have hmF : Measurable F := ((Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.measurable.comp
    ((hmA.comp (hm Finset.univ).neg).mul hmW)).mul (Finset.measurable_prod _ fun j _ =>
      anchored_measurable a e (u j) (p j) 0 (hm (s j)) (hm (t j)))
  have pos (j) : 0≤softLeg a (p j) := mul_nonneg (exp_pos _).le (le_min zero_le_one (norm_nonneg _))
  have hpt (q : Fin n→OSFourSpace) : ‖F q‖ ≤ c*∏ i,f i (q i) := by
    let S := ∑ i,‖q i‖
    have hS : 0≤S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hpfx (U : Finset (Fin n)) : ‖∑ i∈U,q i‖≤S := (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _))
    let y := fun j => ∑ i∈s j,q i
    let z := fun j => ∑ i∈t j,q i
    have geom (j) : ‖z j-y j‖*(1+‖y j-0‖+‖z j-0‖) ≤ 4*(1+S)^2 := by
      simp only [sub_zero]
      have h₁ := (norm_sub_le (z j) (y j)).trans (add_le_add (hpfx _) (hpfx _))
      have h₂ := add_le_add (add_le_add_left (hpfx (s j)) 1) (hpfx (t j))
      have h := mul_le_mul h₁ h₂ (by positivity) (add_nonneg hS hS)
      nlinarith only [h,hS,sq_nonneg S]
    have g := Finset.prod_le_prod (s:=Finset.univ)
      (fun j _ => mul_nonneg (norm_nonneg _) (by positivity)) (fun j _ => geom j)
    rw [Finset.prod_const,Finset.card_univ,mul_pow,←pow_mul] at g
    have hP := pow_le_pow_left₀ (by positivity : 0≤1+S)
      (one_add_sum_le_prod (fun i => ‖q i‖) (fun _ => norm_nonneg _)) (2*r)
    rw [←Finset.prod_pow] at hP
    rw [Fintype.card_fin] at g
    have gw := g.trans (mul_le_mul_of_nonneg_left hP (by positivity))
    have hmarked := anchored_contact_bound a e u p y z 0
    rw [Fintype.card_fin] at hmarked
    have hcontact := hmarked.trans
      (mul_le_mul_of_nonneg_left gw (mul_nonneg (pow_nonneg (abs_nonneg e) r)
        (Finset.prod_nonneg fun j _ => pos j)))
    have hword := (List.ofFn (fun i => K i (q i))).norm_prod_le
    simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at hword
    have hmatrix := (wilson_trace_le_opnorm (A (-(∑ i,q i))*normalOrderedWord (fun i => K i (q i)))).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
        (mul_le_mul (hA _) hword (norm_nonneg _) hB)) (by norm_num : (0:ℝ)≤4))
    change ‖(A (-(∑ i,q i))*normalOrderedWord (fun i => K i (q i))).trace *
      ∏ j,anchoredLink a e (u j) (p j) 0 (y j) (z j)‖ ≤ _
    rw [norm_mul]
    apply (mul_le_mul hmatrix hcontact (norm_nonneg _) (by positivity)).trans_eq
    simp only [f,c,Finset.prod_mul_distrib]
    ring
  have hi := (Integrable.fintype_prod hK).const_mul c
  have hI := hi.mono' hmF.aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hI,(integral_mono hI.norm hi hpt).trans_eq ?_⟩
  rw [integral_const_mul,integral_fintype_prod_eq_prod f]

private theorem spin_kernel_continuous (σ : ℝ) : Continuous (spinKernel σ) := by
  have hd : Continuous (density σ) := by unfold density wilsonHeatWindow; fun_prop
  have hs : Continuous diracSlash := by
    unfold diracSlash
    exact continuous_finset_sum _ (fun j _ =>
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).smul continuous_const)
  exact (hd.div_const _).smul hs

private theorem spin_kernel_norm {σ : ℝ} (hσ : 0<σ) (z : OSFourSpace) :
    ‖spinKernel σ z‖ = (density σ z/(2*σ^2))*‖z‖ := by
  rw [spinKernel,norm_smul,wilson_slash_opnorm,Real.norm_of_nonneg]
  exact div_nonneg (density_pos hσ z).le (by positivity)

private theorem spin_kernel_uniform {σ : ℝ} (hσ : 0<σ) :
    ∃ B : ℝ, 0≤B ∧ ∀z, ‖spinKernel σ z‖≤B := by
  let c := 4*σ^2
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨(1+c)/((4*π*σ^2)^2*(2*σ^2)),by positivity,?_⟩
  intro z
  let b := ‖z‖^2/c
  have hb : 0≤b := div_nonneg (sq_nonneg _) hc.le
  have h₁ : ‖z‖≤1+‖z‖^2 := by nlinarith [sq_nonneg (‖z‖-1/2)]
  have h₂ : b ≤ exp b := by linarith only [Real.add_one_le_exp b]
  have he : 1≤exp b := one_le_exp hb
  have h₃ : ‖z‖≤(1+c)*exp b := by
    rw [add_mul,one_mul]
    apply h₁.trans
    have hcB : c*b = ‖z‖^2 := by dsimp [b]; field_simp
    exact add_le_add he (hcB ▸ mul_le_mul_of_nonneg_left h₂ hc.le)
  have h' := (div_le_iff₀ (exp_pos b)).mpr h₃
  rw [spin_kernel_norm hσ,density_eq]
  change exp (-‖z‖^2/c)/(4*π*σ^2)^2/(2*σ^2)*‖z‖ ≤ _
  rw [neg_div,show ‖z‖^2/c=b from rfl,exp_neg]
  exact (Eq.trans_le (by ring) (div_le_div_of_nonneg_right h' (by positivity)))

private theorem spin_kernel_moment {σ : ℝ} (hσ : 0<σ) (d : ℕ) :
    Integrable (fun z => (1+‖z‖)^d*‖spinKernel σ z‖) := by
  have hi := ((density_moment hσ 1).add (density_moment hσ (d+1))).const_mul
    ((2:ℝ)^(d-1)/(2*σ^2))
  apply hi.mono' (((measurable_const.add measurable_norm).pow_const _).mul (spin_kernel_continuous σ).norm.measurable).aestronglyMeasurable
  apply ae_of_all _ fun z => ?_
  simp only [Pi.add_apply,pow_one,Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity : (0:ℝ)≤1+‖z‖) _) (norm_nonneg _))]
  rw [spin_kernel_norm hσ]
  have h := mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg z) d)
    (mul_nonneg (div_nonneg (density_pos hσ z).le (by positivity : (0:ℝ)≤2*σ^2)) (norm_nonneg z))
  simp only [one_pow] at h
  exact h.trans_eq (by rw [pow_succ]; ring)

/-- A diagonal resolvent string, after selecting the regular or identity
part of each free inverse. The remaining inverse slots use the actual
regular kernel. The distinguished closing mark and other marked steps
use the spin-weighted Gaussian kernel. -/
theorem heat_resolvent_diagonal_string {m σ : ℝ} (hm : 0<m) (hσ : 0<σ)
    (regs : Finset (Fin n)) (atoms : ℕ) (r : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a e : ℝ) (u : Fin r→UnitVector OSFourSpace)
    (p : Fin r→OSFourSpace) (s t : Fin r→Finset (Fin n)) (v : ℝ) (hv : m≤v),
      let K := fun i : Fin n => if i∈regs then regularHeatKernel hσ (hm.trans_le hv) else spinKernel σ
      let F := fun q => ((v⁻¹^atoms:ℝ):ℂ)*diagonalValue (spinKernel σ) K a e u p s t q
      Integrable F ∧ (∫ q,‖F q‖) ≤ C*(|e|^r*(∏ j,softLeg a (p j)))*v⁻¹^(atoms+regs.card) := by
  obtain ⟨B₀,hB₀,H₀⟩ := spin_kernel_uniform hσ
  obtain ⟨B,hB,H⟩ := full_free_kernel_weighted hσ hm (2*r)
  let W := fun z : OSFourSpace => (1+‖z‖)^(2*r)*‖spinKernel σ z‖
  have hW := spin_kernel_moment hσ (2*r)
  let J := ∫z,W z
  have hJ : 0≤J := integral_nonneg fun z => mul_nonneg (by positivity) (norm_nonneg _)
  let D := max B J
  have hD : 0≤D := hB.trans (le_max_left ..)
  refine ⟨4*B₀*4^r*D^n,by positivity,?_⟩
  intro a e u p s t v hv K F
  have hvp := hm.trans_le hv
  have hvi : 0≤v⁻¹ := inv_nonneg.mpr hvp.le
  have hreg := H v hv
  have hmk (i : Fin n) : Measurable (K i) := by
    dsimp only [K]
    split_ifs
    · exact measurable_const.smul (displacementTransform (normalizedHeatMultiplier hσ hvp)).continuous.measurable
    · exact (spin_kernel_continuous σ).measurable
  have hi (i : Fin n) : Integrable (fun z => (1+‖z‖)^(2*r)*‖K i z‖) := by
    dsimp only [K]; split_ifs
    · exact hreg.1
    · exact hW
  have hbound (i : Fin n) : (∫ z,(1+‖z‖)^(2*r)*‖K i z‖) ≤ D*(if i∈regs then v⁻¹ else 1) := by
    by_cases h : i∈regs
    · simp only [K,if_pos h]
      exact ((le_add_of_nonneg_left hvi).trans hreg.2).trans (by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (le_max_left ..) hvi)
    · simp only [K,if_neg h,mul_one]
      exact le_max_right ..
  obtain ⟨hI,hL⟩ := diagonal_convolution_bound (spinKernel σ) K a e u p s t (spin_kernel_continuous σ).measurable hmk hB₀ H₀ hi
  have prod := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => integral_nonneg (fun z => mul_nonneg
    (by positivity : (0:ℝ)≤(1+‖z‖)^(2*r)) (norm_nonneg (K i z)))) (fun i _ => hbound i)
  have hpower : (∏ i : Fin n,if i∈regs then v⁻¹ else 1) = v⁻¹^regs.card := by
    rw [←Finset.prod_filter]
    simp
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hpower] at prod
  have hs : 0≤∏ j,softLeg a (p j) := Finset.prod_nonneg fun j _ => mul_nonneg (exp_pos _).le
    (le_min zero_le_one (norm_nonneg _))
  refine ⟨hI.const_mul _,?_⟩
  simp only [F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hvi atoms),integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left prod (by positivity))) (pow_nonneg hvi atoms)).trans_eq
  rw [pow_add]
  ring

/-- Joint integration over all continuum displacements and the auxiliary
mass. A positive-order inverse derivative has at least two free inverse
slots, each represented by either its atom or its regular kernel. -/
theorem heat_resolvent_string_mass_integral {m σ : ℝ} (hm : 0<m) (hσ : 0<σ)
    (regs : Finset (Fin n)) (atoms r : ℕ) (hslots : 2≤atoms+regs.card) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a e : ℝ) (u : Fin r→UnitVector OSFourSpace)
    (p : Fin r→OSFourSpace) (s t : Fin r→Finset (Fin n)),
      let K := fun (v : ℝ) (i : Fin n) =>
        if i∈regs then regularHeatKernel hσ (hm.trans_le (le_max_left m v)) else spinKernel σ
      let F := fun b : ℝ × (Fin n→OSFourSpace) => (((max m b.1)⁻¹^atoms:ℝ):ℂ) *
        diagonalValue (spinKernel σ) (K b.1) a e u p s t b.2
      let μ := volume.restrict (Ioi m)
      Integrable F (μ.prod volume) ∧ (∫ b,‖F b‖ ∂μ.prod volume) ≤ C*(|e|^r*∏ j,softLeg a (p j)) := by
  let μ := volume.restrict (Ioi m)
  let g := fun v : ℝ => v⁻¹^(atoms+regs.card)
  have hj : (1:ℝ)<((atoms+regs.card:ℕ):ℝ) := by exact_mod_cast (by omega : 1<atoms+regs.card)
  have hi := integrableOn_Ioi_rpow_of_lt (neg_lt_neg hj) hm
  have hg : Integrable g μ := by
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change v^(-((atoms+regs.card:ℕ):ℝ))=v⁻¹^(atoms+regs.card)
    rw [rpow_neg (hm.trans hv).le,rpow_natCast,inv_pow]
  obtain ⟨B,hB,H⟩ := heat_resolvent_diagonal_string hm hσ regs atoms r
  have hf0 : 0≤∫ v,g v ∂μ := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact pow_nonneg (inv_nonneg.mpr (hm.trans hv).le) _)
  refine ⟨B*∫ v,g v ∂μ,mul_nonneg hB hf0,?_⟩
  intro a e u p s t K F
  dsimp only
  let D := B*(|e|^r*∏ j,softLeg a (p j))
  have hsec (v : ℝ) := H a e u p s t (max m v) (le_max_left m v)
  have hK (i : Fin n) : Measurable (fun b : ℝ × (Fin n→OSFourSpace) => K b.1 i (b.2 i)) := by
    dsimp only [K]
    split_ifs
    · exact regular_heat_kernel_measurable (Z:=ℝ×(Fin n→OSFourSpace)) (v:=fun b => max m b.1) (z:=fun b => b.2 i)
        hσ (fun b => hm.trans_le (le_max_left m b.1))
        (measurable_const.max measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
    · exact (spin_kernel_continuous σ).measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have hsum (S : Finset (Fin n)) : Measurable (fun b : ℝ × (Fin n→OSFourSpace) => ∑ i∈S,b.2 i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd
  have hlist (L : List (Fin n)) : Measurable (fun b : ℝ × (Fin n→OSFourSpace) =>
      (L.map (fun i => K b.1 i (b.2 i))).prod) := by
    induction L with
    | nil => exact measurable_const
    | cons i _ ih => exact (hK i).mul ih
  have hW : Measurable (fun b : ℝ × (Fin n→OSFourSpace) => normalOrderedWord (fun i => K b.1 i (b.2 i))) := by
    simpa only [normalOrderedWord,List.map_ofFn,Function.comp_def] using hlist (List.ofFn fun i : Fin n => i)
  have hF : Measurable F := (Complex.continuous_ofReal.measurable.comp
    ((measurable_const.max measurable_fst).inv.pow_const atoms)).mul
    (((Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.measurable.comp
      (((spin_kernel_continuous σ).measurable.comp (hsum Finset.univ).neg).mul hW)).mul
      (Finset.measurable_prod _ fun j _ => anchored_measurable a e (u j) (p j) 0 (hsum _) (hsum _)))
  have bound : ∀ᵐ v ∂μ, (∫ q,‖F (v,q)‖) ≤ D*g v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have h := (hsec v).2
    change (∫ q,‖F (v,q)‖) ≤ D*((max m v)⁻¹)^(atoms+regs.card) at h
    simpa only [g,max_eq_right (le_of_lt (show m<v from hv))] using h
  have hI : Integrable F (μ.prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun v => (hsec v).1),(hg.const_mul D).mono'
      hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [bound] with v hv
    exact (Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _)).le.trans hv
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI.norm]
  apply (integral_mono_ae hI.integral_norm_prod_left (hg.const_mul D) bound).trans_eq
  rw [integral_const_mul]; dsimp [D]; ring

end UV.HeatLinkMarks

import UV.PairCurvatureContinuum

/-! External Fourier fields at arbitrary insertion origins. The real and
imaginary parts of a complex mode are the two real quadratures. The
external frequency and spatial transfer used in the Euclidean time
integral come from the very same four-vector. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace ComplexConjugate
namespace UV.PairCurvature.Continuum
open Dressing

abbrev Polar := SectorPlane.UnitVector DiracMomentum

def mode (Q x : DiracMomentum) := Complex.exp ((⟪Q,x⟫:ℂ)*Complex.I)

def potential (Q : DiracMomentum) (u : Polar) (x : DiracMomentum) (j : Fin 4) :=
  -Complex.I*(u.val j:ℂ)*mode Q x

theorem two_quadratures (Q : DiracMomentum) (u : Polar) (x : DiracMomentum) (j : Fin 4) :
    (potential Q u x j).re = u.val j*Real.sin ⟪Q,x⟫ ∧
    (potential Q u x j).im = -u.val j*Real.cos ⟪Q,x⟫ := by
  simp [potential,mode,Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem derivative_at_insertion (Q : DiracMomentum) (u : Polar) (x : DiracMomentum) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ => potential Q u (x+t • (osAxis i).val) j)
      (mode Q x*(Q i:ℂ)*(u.val j:ℂ)) 0 := by
  have axis : ⟪Q,(osAxis i).val⟫=Q i := by simp [osAxis,EuclideanSpace.inner_single_right]
  have h := (((((hasDerivAt_id (0:ℝ)).mul_const (Q i)).const_add ⟪Q,x⟫).ofReal_comp.mul_const
    Complex.I).cexp.const_mul (-Complex.I*(u.val j:ℂ)))
  simp only [id_eq,one_mul,zero_mul,add_zero] at h
  simp only [potential,mode,inner_add_right,real_inner_smul_right,axis]
  apply h.congr_deriv
  linear_combination (norm := ring) -Complex.exp ((⟪Q,x⟫:ℂ)*Complex.I)*(Q i:ℂ)*(u.val j:ℂ)*Complex.I_sq

def strength (Q : DiracMomentum) (u : Polar) (x : DiracMomentum) (e : ℝ) (a : Index) :=
  (-(e:ℂ)/2) * (deriv (fun t : ℝ => potential Q u (x+t • (osAxis a.1).val) a.2) 0 -
    deriv (fun t : ℝ => potential Q u (x+t • (osAxis a.2).val) a.1) 0)

def tensor (Q : DiracMomentum) (u : Polar) (a : Index) : ℂ :=
  (((Q a.1*u.val a.2-Q a.2*u.val a.1)/2:ℝ):ℂ)

theorem strength_formula (Q : DiracMomentum) (u : Polar) (x : DiracMomentum) (e : ℝ) (a : Index) :
    strength Q u x e a = -(e:ℂ)*mode Q x*tensor Q u a := by
  rw [strength,(derivative_at_insertion ..).deriv,(derivative_at_insertion ..).deriv]
  unfold tensor
  push_cast
  ring

theorem mode_shift (Q x y : DiracMomentum) :
    mode Q (x+y) * star (mode Q x) = mode Q y := by
  simp only [mode,Complex.star_def,←Complex.exp_conj,←Complex.exp_add,
    inner_add_right,Complex.ofReal_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

theorem strength_product (Q : DiracMomentum) (u v : Polar) (x : DiracMomentum)
    (e : ℝ) (a b : Index) :
    strength Q u x e a * star (strength Q v x e b) =
      (e:ℂ)^2 * (tensor Q u a * star (tensor Q v b)) := by
  have h : mode Q x * star (mode Q x) = 1 := by
    simpa [mode] using mode_shift Q x 0
  rw [strength_formula,strength_formula,star_mul,star_mul,star_neg,show star (e:ℂ) = (e:ℂ) from Complex.conj_ofReal e]
  linear_combination (norm := ring) (e:ℂ)^2*tensor Q u a*star (tensor Q v b)*h

def oneOrder {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (ω : ℝ) (Q x : DiracMomentum)
    (u v : Polar) (e : ℝ) (K L : Excited) (M : Module.End ℂ PairH) (D : PairH) :=
  ∑ a : Index, ∑ b : Index, strength Q u x e a * star (strength Q v x e b) *
    ∫ t in Set.Ioi (0:ℝ), orderedKernel hm hℓ P ω b a K L M D t

def barePhoton {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (ω : ℝ) (x : DiracMomentum)
    (u v : Polar) (e : ℝ) (K L : Excited) (M : Module.End ℂ PairH) (D : PairH) :=
  let Q := massiveCarrier ω P
  oneOrder hm hℓ P ω Q x u v e K L M D + oneOrder hm hℓ P (-ω) Q x v u e L K M D

open private relativeOrderedResponse pairExternalField from UV.ContinuePairBoostRawResponse

theorem bare_photon_eq {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (ω : ℝ) (x : DiracMomentum)
    (u v : Polar) (e : ℝ) (K L : Excited) (M : Module.End ℂ PairH) (D : PairH) :
    barePhoton hm hℓ P ω x u v e K L M D =
      (e:ℂ)^2 * relativeTwoSourceResponse (fun _ _ => 1) m ℓ ω P (massiveCarrier ω P) u v := by
  unfold barePhoton oneOrder
  simp only [strength_product,(continuum_ordered hm hℓ ..).2,relativeTwoSourceResponse,
    relativeOrderedResponse,pairExternalField,tensor,one_mul,mul_add,Finset.mul_sum,mul_assoc]

/-- The same constant works for all insertion origins, unit
polarizations, and normal-ordered excited-sector entries. -/
theorem bare_photon_soft {m ℓ R : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (hR : 0≤R) (e : ℝ) :
    ∃ B : ℝ, 0≤B ∧ ∀ P : Spatial, ‖P‖≤R → ∀ (ω : ℝ) (x : DiracMomentum)
      (u v : Polar) (K L : Excited) (M : Module.End ℂ PairH) (D : PairH),
      ‖barePhoton hm hℓ P ω x u v e K L M D‖ ≤ B * ‖massiveCarrier ω P‖^2 := by
  obtain ⟨B,hB,h⟩ := relative_two_source_quadratic (fun _ _ => 1) (by simp) hm hℓ hR
  refine ⟨‖(e:ℂ)^2‖ * B,by positivity,?_⟩
  intro P hP ω x u v K L M D
  rw [bare_photon_eq,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h P hP ω _ u v) (norm_nonneg _)


abbrev SpinKinetic := Spatial → Matrix Vacuum.Slot Vacuum.Slot ℂ

/-- Joint cut on both physical momenta and the relative time. The
differentiated external fields are evaluated at an arbitrary common
insertion origin, with the relative time phase inside physicalTime. -/
def cutOrder (m ℓ : ℝ) (P : Spatial) (ω : ℝ) (Q x : DiracMomentum)
    (u v : Polar) (e : ℝ) (H J C : SpinKinetic) (d : Spatial → DiracMatrix) (n : ℕ) :=
  ∑ a : Index, ∑ b : Index, strength Q u x e a * star (strength Q v x e b) *
    ∫ z in {z : Spatial × ℝ | max ‖z.1‖ (max ‖P-z.1‖ |z.2|)≤n},
      Vacuum.physicalTime m ℓ ω P b.1 b.2 a.1 a.2 H J C d z
      ∂(volume : Measure Spatial).prod (volume.restrict (Set.Ioi (0:ℝ)))

theorem one_order_limit {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (ω : ℝ)
    (Q x : DiracMomentum) (u v : Polar) (e : ℝ) (H J C : SpinKinetic) (d : Spatial → DiracMatrix)
    (K L : Excited) (M : Module.End ℂ PairH) (D : PairH) :
    Tendsto (cutOrder m ℓ P ω Q x u v e H J C d) atTop
      (𝓝 (oneOrder hm hℓ P ω Q x u v e K L M D)) := by
  unfold cutOrder oneOrder
  refine tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => ?_
  rw [(continuum_ordered hm hℓ P ω b a K L M D).2]
  exact tendsto_const_nhds.mul (simultaneous_cutoff_limit hm hℓ ω P b.1 b.2 a.1 a.2 H J C d)

theorem bare_photon_limit {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (ω : ℝ)
    (x : DiracMomentum) (u v : Polar) (e : ℝ) (H J C : SpinKinetic) (d : Spatial → DiracMatrix)
    (K L : Excited) (M : Module.End ℂ PairH) (D : PairH) :
    let Q := massiveCarrier ω P
    Tendsto (fun n => cutOrder m ℓ P ω Q x u v e H J C d n +
      cutOrder m ℓ P (-ω) Q x v u e J H C d n) atTop
      (𝓝 (barePhoton hm hℓ P ω x u v e K L M D)) := by
  intro Q
  exact (one_order_limit hm hℓ P ω Q x u v e H J C d K L M D).add
    (one_order_limit hm hℓ P (-ω) Q x v u e J H C d L K M D)

/-- At a fixed transfer the Fourier components of the two external
tests may be arbitrary complex numbers. The bound is uniform in the
polarizations and insertion points, before summing over components. -/
theorem fourier_tests {m ℓ R : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (hR : 0≤R) (e : ℝ) :
    ∃ B : ℝ, 0≤B ∧ ∀ P : Spatial, ‖P‖≤R → ∀ (ω : ℝ) (x : DiracMomentum)
      (f g : Fin 4 → ℂ) (K L : Excited) (M : Module.End ℂ PairH) (D : PairH),
      (∑ i : Fin 4, ∑ j : Fin 4, ‖f i * star (g j) *
        barePhoton hm hℓ P ω x (osAxis i) (osAxis j) e K L M D‖) ≤
        (∑ i, ‖f i‖)*(∑ j, ‖g j‖)*B*‖massiveCarrier ω P‖^2 := by
  obtain ⟨B,hB,h⟩ := bare_photon_soft hm hℓ hR e
  refine ⟨B,hB,?_⟩
  intro P hP ω x f g K L M D
  rw [mul_assoc _ B,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul,norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left (h P hP ω x _ _ K L M D) (by positivity)

end UV.PairCurvature.Continuum

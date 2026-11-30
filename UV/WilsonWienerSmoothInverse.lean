import UV.WilsonWienerRealExtension
import UV.WilsonWienerReconstruction

/-! The same real extension gives an invertible smooth Clifford symbol
at every charged momentum, and its hopping budget is uniform in k. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Filter MeasureTheory Finset AddCircle UnitAddTorus Complex
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

private theorem wave_smooth (k : Frequency) (j : Fin 4) :
    ContDiff ℝ (⊤:ℕ∞) (fun a => modeWave k j (chartPoint a)) := by
  simp only [modeWave,chartPoint,wave_real]
  apply Complex.contDiff_exp.comp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ j))

theorem spin_smul_smooth {f : Chart → ℂ} {A : Chart → DiracMatrix}
    (hf : ContDiff ℝ (⊤:ℕ∞) f) (hA : ContDiff ℝ (⊤:ℕ∞) A) :
    ContDiff ℝ (⊤:ℕ∞) (fun x => f x • A x) :=
  (isBoundedBilinearMap_smul (𝕜:=ℝ) (𝕜':=ℂ) (E:=DiracMatrix)).contDiff.comp (hf.prodMk hA)

theorem reciprocal_smooth {R : ℝ→ℝ} (hr : ContDiff ℝ (⊤:ℕ∞) R) (j : Fin 4) :
    ContDiff ℝ (⊤:ℕ∞) (fun a => reciprocalOn R (chartPoint a j)) :=
  hr.comp (Complex.reCLM.contDiff.comp (wave_smooth (fun _ => 1) j))

theorem extension_mass_smooth (m w : ℝ) (k : Frequency) :
    ContDiff ℝ (⊤:ℕ∞) (fun y => extensionMass m w k (chartPoint y)) :=
  contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun j _ => Complex.reCLM.contDiff.comp (wave_smooth k j)))

theorem extension_component_smooth {R : ℝ → ℝ} (hr : ContDiff ℝ (⊤:ℕ∞) R) (k : Frequency) (j : Fin 4) :
    ContDiff ℝ (⊤:ℕ∞) (fun y => (extensionMomentum R k (chartPoint y)) j) :=
  (Complex.imCLM.contDiff.comp (wave_smooth k j)).mul (reciprocal_smooth hr j)

theorem extension_norm_sq_smooth {R : ℝ → ℝ} (hr : ContDiff ℝ (⊤:ℕ∞) R) (k : Frequency) :
    ContDiff ℝ (⊤:ℕ∞) (fun y => ‖extensionMomentum R k (chartPoint y)‖^2) := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact ContDiff.sum fun j _ => (extension_component_smooth hr k j).pow 2

def inverse_smooth {m w : ℝ} (hm : 0<m) (hw : 0≤w) {R : ℝ→ℝ} (hr : ContDiff ℝ (⊤:ℕ∞) R) (k : Frequency) :
    SmoothLength (fun x => ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+extensionHop R w k x)⁻¹) where
  lift y := freeDiracPropagator (extensionMass m w k (chartPoint y)) (extensionMomentum R k (chartPoint y))
  read y := extension_inverse hm hw R k _
  smooth := by
    have sm := extension_mass_smooth m w k
    have sn := extension_norm_sq_smooth hr k
    simp only [freeDiracPropagator,freeDiracNumerator,diracSlash]
    apply spin_smul_smooth
    · apply ContDiff.inv
      · exact Complex.ofRealCLM.contDiff.comp (sn.add (sm.pow 2))
      · intro y; apply Complex.ofReal_ne_zero.mpr
        exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (extension_mass_pos hm hw k _))).ne'
    · apply ContDiff.add
      · exact (ContDiff.sum fun j _ => spin_smul_smooth (Complex.ofRealCLM.contDiff.comp (extension_component_smooth hr k j)) contDiff_const).const_smul (-Complex.I)
      · exact spin_smul_smooth (Complex.ofRealCLM.contDiff.comp sm) contDiff_const

def orientedHop (R : ℝ→ℝ) (w : ℝ) (p : Fin 4 × Bool) (x : LengthTorus) : DiracMatrix :=
  (((if p.2 then 1 else -1 : ℝ)*reciprocalOn R (x p.1)/2 : ℝ) : ℂ) • euclideanGamma p.1 -
    ((w/2:ℝ):ℂ) • 1

private theorem signed_wave (j : Fin 4) (z : ℂ) (a w : ℝ) :
    z • (((a/2:ℝ):ℂ) • euclideanGamma j-((w/2:ℝ):ℂ) • 1)+
    conj z • (((-a/2:ℝ):ℂ) • euclideanGamma j-((w/2:ℝ):ℂ) • 1) =
    Complex.I • ((((z.im*a:ℝ):ℂ)) • euclideanGamma j)-((w*z.re:ℝ):ℂ) • 1 := by
  have spin : z*(a/2:ℝ)+conj z*(-a/2:ℝ)=Complex.I*((z.im*a:ℝ):ℂ) := by
    apply Complex.ext <;> (simp [Complex.mul_re,Complex.mul_im]; try ring)
  have scalar : z*(w/2:ℝ)+conj z*(w/2:ℝ)=((w*z.re:ℝ):ℂ) := by
    apply Complex.ext <;> (simp [Complex.mul_re,Complex.mul_im]; try ring)
  simp only [smul_sub,smul_smul,←spin,←scalar,add_smul]
  abel

def oriented_hop_smooth {R : ℝ→ℝ} (hr : ContDiff ℝ (⊤:ℕ∞) R) (w : ℝ)
    (p : Fin 4 × Bool) : SmoothLength (orientedHop R w p) :=
  ⟨fun y => orientedHop R w p (chartPoint y),by
    apply ContDiff.sub _ contDiff_const; apply spin_smul_smooth _ contDiff_const
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (reciprocal_smooth hr p.1)).div_const 2),fun _ => rfl⟩

theorem uniform_extension_budget {R : ℝ→ℝ} (hr : ContDiff ℝ (⊤:ℕ∞) R) (w : ℝ) :
    ∃ B : ℝ,0≤B ∧ ∀ k,Represents B (extensionHop R w k) := by
  let G := orientedHop R w
  obtain ⟨B,hB,shifts⟩ := uniform_shifted_atoms G (oriented_hop_smooth hr w)
  refine ⟨B,hB,fun k => ?_⟩
  let f : Fin 4 × Bool → Frequency := fun p => Pi.single p.1 (if p.2 then k p.1 else -k p.1)
  have eq : (fun x => ∑ p,mFourier (f p) x • G p x)=extensionHop R w k := by
    funext x; rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro j _
    simp only [Fintype.sum_bool,f,G,orientedHop,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,length_axis_character,fourier_neg]
    exact signed_wave j _ _ _
  exact eq ▸ shifts f

end UV.WilsonWiener

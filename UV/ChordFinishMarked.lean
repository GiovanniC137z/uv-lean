import UV.ChordFinishScaled

/-! Quantitative Fourier decay for every charge derivative, including
arbitrarily many photon marks on the very same chord. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open Set Real MeasureTheory Filter UV.HeatLinkMarks UV.FurtherCurvatureShell UV.SectorPlane
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {I : Type} [TopologicalSpace I] {u : I → V}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Data where
  A : V → V
  ha : ContDiff ℝ ∞ A
  σ : ℝ
  hs : σ∈Ioc (0:ℝ) 1
  e : ℝ
  R : ℝ
  hr : 1≤R
  he : ‖e‖≤R
  hw : (σ^2)⁻¹≤R
  hb : ∀ k : ℕ, k ≤ 6 → ∀ z, ‖iteratedFDeriv ℝ k A z‖ ≤ R

structure Point extends Data where
  x : V
  u : V
  hu : ‖u‖≤1

local instance : TopologicalSpace Point := ⊥
local instance : DiscreteTopology Point := ⟨rfl⟩

theorem Data.pos (p : Data) : 0<p.R := zero_lt_one.trans_le p.hr

def Data.α (p : Data) := (1-(p.σ^2)⁻¹)/4

theorem Data.alpha_neg (p : Data) : p.α≤0 := by
  have h := one_le_inv₀ (sq_pos_of_pos p.hs.1) |>.mpr (pow_le_one₀ p.hs.1.le p.hs.2)
  unfold α; linarith

def slow (p : Point) := (p.R^2)⁻¹
theorem slow_pos (p : Point) : 0<slow p := inv_pos.mpr (sq_pos_of_pos p.pos)
theorem slow_le (p : Point) : ‖slow p‖≤1 := by
  rw [Real.norm_of_nonneg (slow_pos p).le]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ p.hr)

def θ (p : Point) (z : V) :=
  ((p.α*slow p)*‖z‖^2:ℝ) + ((p.e/p.R)*(p.R⁻¹*line p.A p.x z):ℝ)*Complex.I

theorem line_jet : Jet Point.u (fun p z => p.R⁻¹*line p.A p.x z) 6 :=
  scaled_line 6 (fun p => p.ha) (fun p => p.hr) (fun p => p.hb) Point.x Point.hu

theorem phase_jet : Jet Point.u θ 6 := by
  have hc (p : Point) : ‖p.α*slow p‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg p.alpha_neg (slow_pos p).le),
      ←neg_mul,slow,←div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos p.pos)]
    unfold Data.α
    nlinarith [p.hr,p.hw]
  have he (p : Point) : ‖p.e/p.R‖≤1 := by
    rw [norm_div,Real.norm_of_nonneg p.pos.le]
    exact (div_le_one p.pos).mpr p.he
  have j := disp 6 (u:=Point.u) continuous_of_discreteTopology Point.hu
  have normJet : Jet Point.u (fun _ z => ‖z‖^2) 6 := by
    convert (j.map (innerSL ℝ)).ap j using 1
    funext i z; exact (real_inner_self_eq_norm_sq z).symm
  have a := ((independent Point.u 6 continuous_of_discreteTopology zero_le_one hc).map
    (ContinuousLinearMap.mul ℝ ℝ)).ap normJet
  have b := ((independent Point.u 6 continuous_of_discreteTopology zero_le_one he).map
    (ContinuousLinearMap.mul ℝ ℝ)).ap line_jet
  exact (a.map Complex.ofRealCLM).add ((b.map Complex.ofRealCLM).mul (fixed _ _ Complex.I))

def scaled (n : ℕ) (i j : Fin 4) (p : Point) (z : V) :=
  Complex.exp (θ p z/(slow p:ℂ)) * ((((p.R⁻¹*line p.A p.x z:ℝ):ℂ)*Complex.I)^n * diracSlash z i j)

theorem scaled_jet (n : ℕ) (i j : Fin 4) :
    Jet (fun p : Point => slow p • p.u) (scaled n i j) 6 := by
  have hθ (p z) : (θ p z).re≤0 := by
    simp only [θ,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg p.alpha_neg (slow_pos p).le) (sq_nonneg _)
  have b := (((line_jet.map Complex.ofRealCLM).mul (fixed _ _ Complex.I)).pow n).mul
    ((disp 6 (u:=Point.u) continuous_of_discreteTopology Point.hu).map (slashMap i j))
  exact (phase_jet.slow_exp continuous_of_discreteTopology slow_le slow_pos hθ).mul
    (b.slow continuous_of_discreteTopology slow_le)

def marked (n : ℕ) (σ e : ℝ) (A : V → V) (x z : V) (i j : Fin 4) :=
  (((line A x z:ℝ):ℂ)*Complex.I)^n * liftedEntry σ e A x z i j

theorem scaled_eq (n : ℕ) (i j : Fin 4) (p : Point) (z : V) :
    marked n p.σ p.e p.A p.x z i j =
      (((p.σ^2)⁻¹^3/2*p.R^n:ℝ):ℂ) * amp 1 (scaled n i j) p z := by
  have hr : p.R≠0 := p.pos.ne'
  have hs : p.σ≠0 := p.hs.1.ne'
  have hr' := Complex.ofReal_ne_zero.mpr hr
  have he : θ p z/(slow p:ℂ) =
      ((p.α*‖z‖^2:ℝ):ℂ) + ((p.e*line p.A p.x z:ℝ):ℂ)*Complex.I := by
    unfold θ slow; push_cast; field_simp
  have hd : density p.σ z = (p.σ^2)⁻¹^2*density 1 z*exp (p.α*‖z‖^2) := by
    rw [density_eq,density_eq]
    have h : -‖z‖^2/(4*p.σ^2) = -‖z‖^2/(4*1^2)+p.α*‖z‖^2 := by unfold Data.α; ring
    rw [h,exp_add]; field_simp
  simp only [marked,amp,scaled,he,Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,
    liftedEntry,chordPhase,spinKernel,Matrix.smul_apply,Complex.real_smul,hd,Complex.ofReal_exp,Complex.ofReal_div,
    Complex.ofReal_ofNat,line,mul_pow,inv_pow]
  field_simp

theorem scaled_bound (n : ℕ) (i j : Fin 4) :
    ∃ C : ℝ, 0≤C ∧ ∀ p : Point, ∀ q : V,
      (1+|⟪p.u,q⟫|)^6 * ‖transform 1 (scaled n i j) p q‖ ≤ C*p.R^12 := by
  have hu (p : Point) : ‖slow p • p.u‖≤1 := by
    rw [norm_smul]; exact mul_le_one₀ (slow_le p) (norm_nonneg _) p.hu
  obtain ⟨B,hB,L⟩ := transform_bound zero_lt_one (scaled_jet n i j).poly
  obtain ⟨C,hC,H⟩ := powers zero_lt_one (scaled_jet n i j) continuous_of_discreteTopology hu
  refine ⟨2^6*(B+C),by positivity,fun p q => ?_⟩
  have high := H p q
  rw [real_inner_smul_left,abs_mul,abs_of_pos (slow_pos p),mul_pow,mul_assoc,slow,inv_pow,
    ←pow_mul,show 2*6=12 by rfl,inv_mul_le_iff₀ (pow_pos p.pos 12)] at high
  by_cases hq : |⟪p.u,q⟫| ≤ 1
  · rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+|⟪p.u,q⟫| ≤ 2) 6)
      ((L p q).trans ((le_add_of_nonneg_right hC).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ p.hr)))) (norm_nonneg _) (by positivity)
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith : 1+|⟪p.u,q⟫| ≤ 2*|⟪p.u,q⟫|) 6) (norm_nonneg _)).trans
    rw [mul_pow,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply high.trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (pow_nonneg p.pos.le _)

def fourierMark (n : ℕ) (σ e : ℝ) (A : V → V) (x q : V) (i j : Fin 4) :=
  ∫ z,phase q z*marked n σ e A x z i j

theorem marked_bound (n : ℕ) (i j : Fin 4) :
    ∃ C : ℝ, 0≤C ∧ ∀ p : Data, ∀ x q : V,
      ‖fourierMark n p.σ p.e p.A x q i j‖ ≤ C*p.R^(n+15)*normalPacketWeight q := by
  obtain ⟨C,hC,H⟩ := scaled_bound n i j
  refine ⟨C,hC,fun p x q => ?_⟩
  let h := ‖q‖⁻¹ • q
  have hh : ‖h‖ ≤ 1 := by
    simp only [h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_le_one
  let b : Point := ⟨p,x,h,hh⟩
  have e' : |⟪b.u,q⟫| = ‖q‖ := by
    change |⟪‖q‖⁻¹ • q,q⟫|=_
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    by_cases hz : ‖q‖=0
    · simp [hz]
    · rw [pow_two,←mul_assoc,inv_mul_cancel₀ hz,one_mul,abs_of_nonneg (norm_nonneg _)]
  have high := H b q
  rw [e'] at high
  have eb : fourierMark n p.σ p.e p.A x q i j =
      (((p.σ^2)⁻¹^3/2*p.R^n:ℝ):ℂ) * transform 1 (scaled n i j) b q := by
    unfold fourierMark transform
    rw [←integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    change phase q z * marked n b.σ b.e b.A b.x z i j = _
    rw [scaled_eq n i j b z,mul_left_comm]
  have hr := p.pos
  have hs := p.hs.1
  rw [eb,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),normalPacketWeight,
    ←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,mul_comm ‖_‖]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_self (by positivity) (by norm_num : (1:ℝ)≤2)).trans
      (pow_le_pow_left₀ (by positivity) p.hw 3)) (pow_nonneg hr.le n))
      high (by positivity) (by positivity)).trans_eq
  change p.R^3*p.R^n*(C*p.R^12)=_
  rw [pow_add]; ring

end UV.RelativeSoft.Chord

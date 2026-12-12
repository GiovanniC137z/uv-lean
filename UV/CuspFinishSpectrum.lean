import UV.CuspFinishCodes

/-! Uniform Gibbs comparison and positive photon measure, simultaneously
for all real unit transverse modes of each coded Hamiltonian. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane
open scoped ComplexInnerProductSpace

def codeTrace (β : ℝ) (c : SpectrumCode) :=
  (∑' j, ENNReal.ofReal (exp (-β*level c j))).toReal

def modeEntry {d : ℝ} (hd : 0<d) (m : ℝ) (i : MaxwellMode) (c : SpectrumCode)
    (j l : ℕ) : ℂ :=
  ⟪state d m c j,formPosition hd i (liftDomain d m (c l).1)⟫

def modeSpectrum {d : ℝ} (hd : 0<d) (m β : ℝ) (i : MaxwellMode) (c : SpectrumCode) :=
  gibbsSpectrum β (codeTrace β c) (level c) (modeEntry hd m i c)

def WeightLaws (k : ℝ) (ρ : Measure ℝ) : Prop :=
  (∀ᵐ s ∂ρ, 0<s) ∧ ρ univ=1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
    ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2))

def freeTrace (d m β : ℝ) := ∑' i, exp (-β*freeEnergy d m i)

variable {L κ m β D g : ℝ} {hL : 0<L} {hκ : 0<κ} {r : Depth} {c : SpectrumCode}

theorem code_lower (form : SharpComparison hL hκ m D)
    (hc : validSpectrum hL hκ m g r c)
    (b : HilbertBasis ℕ ℂ MatterOccupation) (hb : ∀ j, state (lattice hL) m c j=b j) (j : ℕ) :
    let d := lattice hL
    let q := fun i => ‖⟪comparisonBasis i,b j⟫‖^2*freeEnergy d m i
    Summable q ∧ (∑' i,q i)-D*g^2/(r:ℝ)^3 ≤ level c j ∧
      (∑' z, physicalFreeEnergy d m z * ‖b j z‖^2)/2-D*g^2/(r:ℝ)^3 ≤ level c j := by
  have h := form g r (c j).1
  dsimp only at h
  have hstate : liftVector (lattice hL) m (c j).1=b j := hb j
  have hact := (hc.2 j).trans (congrArg ((level c j:ℂ) • ·) (hb j))
  have unit : ⟪b j,b j⟫=(1:ℂ) := by classical simp [orthonormal_iff_ite.mp b.orthonormal]
  rw [hstate,hact,inner_smul_right,unit,mul_one,Complex.ofReal_re] at h
  exact h (b.orthonormal.norm_eq_one j)

/-- Includes every multiplicity. No ordering or pointwise matching of
the interacting and reference eigenvalues is required. -/
theorem code_trace (hm : 0<m) (hβ : 0<β) (form : SharpComparison hL hκ m D)
    (hc : validSpectrum hL hκ m g r c) :
    Summable (fun j => exp (-β*level c j)) ∧
    codeTrace β c = ∑' j,exp (-β*level c j) ∧
    0<codeTrace β c ∧ codeTrace β c ≤ freeTrace (lattice hL) m β*exp (β*(D*g^2/(r:ℝ)^3)) := by
  obtain ⟨b,hb⟩ := hc.1
  have h := code_lower form hc b hb
  obtain ⟨sm,le⟩ := thermal_trace_of_form comparisonBasis b hβ (D*g^2/(r:ℝ)^3)
    (freeEnergy (lattice hL) m) (level c) (free_reference_gibbs (lattice_pos hL) hm hβ)
    (fun j => (h j).1) (fun j => (h j).2.1)
  have eq : codeTrace β c = ∑' j,exp (-β*level c j) := by
    unfold codeTrace
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) sm,
      ENNReal.toReal_ofReal (tsum_nonneg (fun _ => (exp_pos _).le))]
  rw [eq]
  exact ⟨sm,rfl,sm.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _),le.trans_eq (mul_comm ..)⟩

theorem code_weight (hm : 0<m) (hβ : 0<β) (form : SharpComparison hL hκ m D)
    (hc : validSpectrum hL hκ m g r c) (i : MaxwellMode) :
    WeightLaws (photonFrequency (lattice hL) i) (modeSpectrum (lattice_pos hL) m β i c) := by
  let d := lattice hL
  have hd := lattice_pos hL
  have hV := pow_pos hL 3
  have hr := r.2.1
  let v := standingMode hd L
  let J := fun j => projection d (L^3) κ r.val (position L) direction (v j)
  let M := projectedInteractionBound (μ := measure L) d (L^3) κ r.val
  have hM : 0≤M := projectedInteractionBound_nonnegative d (L^3) κ r.val
  have norm (j : MaxwellMode) : ‖J j‖≤M :=
    projection_norm hd hV (mul_pos hκ hr) _ ((standing_modes_orthonormal hd hL).norm_eq_one j)
  have fib (j : MaxwellMode) : Fiber (J j) ∧ Fiber (star (J j)) :=
    projection_fibers hd hV (mul_pos hκ hr) (position_measurable L) direction_measurable (v j)
  obtain ⟨b,hb⟩ := hc.1
  let u := fun j => (c j).1
  have e (j) : u j-((1:ℝ):ℂ) • physicalFreeResolvent d m zero_lt_one (u j) +
      operator hd hr g J hM norm (freeResolventToPhotonDomain d m zero_lt_one (u j))=
        (level c j:ℂ) • b j := by
    rw [Complex.ofReal_one,one_smul,←hb]
    exact hc.2 j
  have res := realized_photon_weight (m:=m) hd zero_lt_one le_rfl hr hβ g J hM norm fib i
    (show IsSelfAdjoint (J i) from projected_real_selfadjoint (position L) direction (v i)
      (standing_mode_real hd L i)) b (level c) u hb e (D*g^2/(r:ℝ)^3)
    (fun j => (code_lower form hc b hb j).2.2) (code_trace hm (half_pos hβ) form hc).1
  have xeq : modeEntry hd m i c = fun j l => ⟪b j,formPosition hd i (liftDomain d m (u l))⟫ :=
    funext fun j => funext fun l => by unfold modeEntry; rw [hb]
  unfold modeSpectrum
  rw [(code_trace hm hβ form hc).2.1,xeq]
  exact ⟨gibbs_positive_energy ..,res.2.1,res.2.2.1,res.2.2.2.1,res.2.2.2.2.1⟩

end UV.ThermalPair.Smeared.Interaction.Cube

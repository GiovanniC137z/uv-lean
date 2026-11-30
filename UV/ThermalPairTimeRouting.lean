import UV.ThermalDuhamelTimes
import UV.ThermalPairPhotonFourier
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exactly the n! ordered chambers of the physical time cube cover it
up to the collisions of two insertion times. This identifies the
simplex measure in a symmetric finite-order Wick calculation. -/
noncomputable section
namespace UV.ThermalPair.Duhamel
open Set MeasureTheory

def timeCube (n : ℕ) (β : ℝ) : Set (Fin n → ℝ) :=
  Set.pi univ (fun _ => Ioo 0 β)

def permutedChamber {n : ℕ} (β : ℝ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ) ⁻¹' timeChamber n β

private theorem permutation_rows {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ x = x ∘ σ.symm := by
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) σ x (σ.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem permuted_chamber_measurable {n : ℕ} (β : ℝ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (permutedChamber β σ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).measurable (timeChamber_measurable n β)

theorem permuted_chambers {n : ℕ} (β : ℝ) :
    (⋃ σ : Equiv.Perm (Fin n), permutedChamber β σ)=
      {x | x∈timeCube n β ∧ Function.Injective x} := by
  ext x
  constructor
  · intro hx
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hx
    have h : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ) x ∈ timeChamber n β := hσ
    rw [permutation_rows] at h
    change StrictMono (x ∘ σ.symm) ∧ ∀ i, 0<(x ∘ σ.symm) i ∧ (x ∘ σ.symm) i<β at h
    change x∈timeCube n β ∧ Function.Injective x
    constructor
    · exact fun i _ => by simpa [Function.comp_def] using h.2 (σ i)
    · intro a b e
      exact σ.injective (h.1.injective (by simpa [Function.comp_def] using e))
  · rintro ⟨hx,hxinj⟩
    apply Set.mem_iUnion.mpr
    refine ⟨(Tuple.sort x).symm,?_⟩
    change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Tuple.sort x).symm) x ∈ timeChamber n β
    rw [permutation_rows,Equiv.symm_symm]
    refine ⟨fun i j hij => lt_of_le_of_ne (Tuple.monotone_sort x hij.le)
      (fun e => hij.ne ((Tuple.sort x).injective (hxinj e))),fun i => ?_⟩
    exact hx ((Tuple.sort x) i) (Set.mem_univ _)

theorem permuted_chambers_disjoint {n : ℕ} (β : ℝ) :
    Pairwise (fun σ τ : Equiv.Perm (Fin n) => Disjoint (permutedChamber β σ) (permutedChamber β τ)) := by
  intro σ τ hne
  refine Set.disjoint_left.mpr (fun x hx hy => hne ?_)
  have sx : x ∘ σ.symm ∈ timeChamber n β := by simpa [permutedChamber,permutation_rows] using hx
  have tx : x ∘ τ.symm ∈ timeChamber n β := by simpa [permutedChamber,permutation_rows] using hy
  have inj : Function.Injective x := by
    have hh := Set.mem_iUnion.mpr ⟨σ,hx⟩
    rw [permuted_chambers] at hh
    exact hh.2
  have e := ((Tuple.comp_sort_eq_comp_iff_monotone (σ := σ.symm) (f := x)).mpr sx.1.monotone).trans
    (((Tuple.comp_sort_eq_comp_iff_monotone (σ := τ.symm) (f := x)).mpr tx.1.monotone).symm)
  have same : σ.symm=τ.symm := Equiv.ext (fun i => inj (congrFun e i))
  exact (congrArg Equiv.symm same).trans (Equiv.symm_symm τ)

theorem time_collision_null {n : ℕ} {i j : Fin n} (h : i≠j) :
    volume {x : Fin n → ℝ | x i=x j}=0 := by
  classical
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i - LinearMap.proj j
  have e : {x : Fin n → ℝ | x i=x j}=((LinearMap.ker L):Set (Fin n → ℝ)) := by
    ext x
    simp [L,LinearMap.mem_ker,sub_eq_zero]
  have hk : (LinearMap.ker L)≠⊤ := by
    intro ht
    let x : Fin n → ℝ := Pi.single i 1
    have he : x∈(LinearMap.ker L) := ht ▸ Submodule.mem_top
    have l : x i=x j := by
      change x∈{a : Fin n → ℝ | a i=a j}
      rw [e]
      exact he
    simp [x,Pi.single_eq_of_ne (Ne.symm h)] at l
  rw [e]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hk

theorem time_injective_ae (n : ℕ) : ∀ᵐ x : Fin n → ℝ ∂volume, Function.Injective x := by
  have h : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ i j, i≠j → x i≠x j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases e : i=j
    · simp [e]
    · simpa [e,ae_iff,not_ne_iff] using time_collision_null e
  filter_upwards [h] with x hx i j e
  by_contra ne
  exact hx i j ne e

/-- A symmetric time-ordered integrand over the cube has precisely the
factor n! relative to its integral over the positive gap simplex. -/
theorem symmetric_cube_integral {n : ℕ} {β : ℝ} (hβ : 0<β) (f : (Fin n → ℝ) → ℂ)
    (hf : IntegrableOn f (timeCube n β))
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ), t∈timeCube n β → f (t ∘ σ)=f t) :
    (∫ t in timeCube n β,f t)=(n.factorial:ℂ)*(∫ u in simplex n β,f (times n u)) := by
  classical
  have aeEq : (⋃ σ : Equiv.Perm (Fin n), permutedChamber β σ) =ᵐ[volume] timeCube n β := by
    rw [permuted_chambers]
    filter_upwards [time_injective_ae n] with x hx
    exact propext (and_iff_left hx)
  have sub (σ : Equiv.Perm (Fin n)) : permutedChamber β σ ⊆ timeCube n β := by
    intro x hx
    have e := Set.mem_iUnion.mpr ⟨σ,hx⟩
    rw [permuted_chambers] at e
    exact e.1
  have chamber (σ : Equiv.Perm (Fin n)) :
      (∫ t in permutedChamber β σ,f t)=(∫ t in timeChamber n β,f t) := by
    let E := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
    have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ
    calc
      _ = ∫ t in permutedChamber β σ,f (E t) := by
        apply setIntegral_congr_fun (permuted_chamber_measurable β σ)
        intro t ht
        change f t=f (E t)
        rw [show E t=t ∘ σ.symm from permutation_rows σ t,hsymm σ.symm t (sub σ ht)]
      _ = _ := hp.setIntegral_preimage_emb E.measurableEmbedding f _
  rw [setIntegral_congr_set aeEq.symm, integral_iUnion_fintype (permuted_chamber_measurable β)
    (permuted_chambers_disjoint β) (fun σ => hf.mono_set (sub σ))]
  simp only [chamber,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  apply congrArg ((n.factorial:ℂ)*·)
  have h := physical_time_measure hβ n
  have hm : AEStronglyMeasurable f ((volume.restrict (simplex n β)).map (times n)) := by
    rw [h.map_eq]
    exact (hf.mono_set (fun x (hx : x∈timeChamber n β) => fun i _ => hx.2 i)).1
  rw [←integral_map h.measurable.aemeasurable hm,h.map_eq]


/-- At one pair vertex the signed sum of the two half-integer charged
frequencies has an integer winding. The photon has its own integer
carrier frequency with the same thermal spacing. -/
theorem pair_vertex_frequency (t : ℝ) (b : Bool) (p q k : ℤ) :
    (if b then Graph.fermionFrequency t p+Graph.fermionFrequency t q
      else -(Graph.fermionFrequency t p+Graph.fermionFrequency t q))+t*(k:ℝ) =
    t*((((if b then p+q+1 else -(p+q+1))+k : ℤ)):ℝ) := by
  cases b <;> simp [Graph.fermionFrequency] <;> ring

/-- Fourier integration at one insertion selects its exact integer
winding conservation condition on the thermal circle. -/
theorem thermal_frequency_selection {β : ℝ} (hβ : 0<β) (k : ℤ) :
    (∫ t in Ioo (0:ℝ) β, Complex.exp (Complex.I*((2*Real.pi/β*(k:ℝ):ℝ):ℂ)*(t:ℂ))) =
      if k=0 then (β:ℂ) else 0 := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hβ.le]
  by_cases hk : k=0
  · subst k
    simp
  · rw [if_neg hk]
    have hν : 2*Real.pi/β*(k:ℝ)≠0 :=
      mul_ne_zero (div_pos (by positivity) hβ).ne' (Int.cast_ne_zero.mpr hk)
    have ha := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hν)
    rw [integral_exp_mul_complex ha,PhotonTrace.boson_phase hβ k]
    simp

/-- For a fixed finite Fourier assignment, the integrations over the
full time cube enforce the independent conservation equations at all
vertices. Each insertion contributes one unnormalized factor β. -/
theorem thermal_cube_frequency_selection {n : ℕ} {β : ℝ} (hβ : 0<β) (k : Fin n → ℤ) :
    (∫ t in timeCube n β, ∏ i, Complex.exp (Complex.I*((2*Real.pi/β*(k i:ℝ):ℝ):ℂ)*(t i:ℂ))) =
      ∏ i, (if k i=0 then (β:ℂ) else 0) := by
  change (∫ t, ∏ i, Complex.exp (Complex.I*((2*Real.pi/β*(k i:ℝ):ℝ):ℂ)*(t i:ℂ))
    ∂((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (timeCube n β)))=_
  rw [timeCube,Measure.restrict_pi_pi]
  calc
    _ = ∏ i : Fin n, ∫ x in Ioo (0:ℝ) β,
        Complex.exp (Complex.I*((2*Real.pi/β*(k i:ℝ):ℝ):ℂ)*(x:ℂ)) :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 β))
        (fun (i : Fin n) (x : ℝ) => Complex.exp (Complex.I*((2*Real.pi/β*(k i:ℝ):ℝ):ℂ)*(x:ℂ)))
    _ = _ := Finset.prod_congr rfl (fun i _ => thermal_frequency_selection hβ (k i))

end UV.ThermalPair.Duhamel

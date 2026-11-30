import UV.ThermalDuhamelModeSeries
import UV.ThermalDuhamelWordSeries

/-! Exact mode resolution of the full physical Gibbs diagonal at each
point of the positive time simplex. -/

noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real Set Duhamel

set_option maxHeartbeats 600000 in
/-- On a positive gap simplex the full ordered vacuum trace is the
absolutely convergent sum of traces with independent photon modes at
every interaction. These are the terms of the physical cubic-box word. -/
theorem occupation_word_mode_sum {d m β r : ℝ}
    (T : OccupationDynamics d m β (0 : domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → Op MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (K : Op MatterOccupation)
    (cols : let U := occupationInFreeBasis T hd hm hβ
      ∀ j, K (U.basis j)=((sqrt (1+(U.energy j+U.cost)))⁻¹:ℝ) •
        operator hd hr g J hM hJ ⟨U.basis j,U.photon (U.eigen j).choose⟩)
    {n : ℕ} {u : Fin n → ℝ} (hu : u∈simplex n β) :
    let U := occupationInFreeBasis T hd hm hβ
    let Q := fun s => K.comp (occupationGraphHeat U s)
    let P := occupationHeat U (β-∑ i,u i)
    ∃ A : Fin n → MaxwellMode → Op MatterOccupation,
      (∀ i x, ∃ hx : occupationHeat U (u i) x∈domain d,
        ∀ j, A i j x = term hd r g J ⟨occupationHeat U (u i) x,hx⟩ j) ∧
      Summable (fun j : Fin n → MaxwellMode => ‖diagonalTrace U.basis (P*word (fun i => A i (j i)))‖) ∧
      diagonalTrace U.basis (insertionWord Q (occupationHeat U) β u) =
        ∑' j : Fin n → MaxwellMode, diagonalTrace U.basis (P*word (fun i => A i (j i))) := by
  classical
  letI : Nontrivial MatterOccupation := by
    let z : JointOccupation := (∅,0)
    refine ⟨⟨lp.single 2 z 1,0,?_⟩⟩
    intro h
    have e := congrArg (fun f : MatterOccupation => f z) h
    simp only [lp.single_apply,Pi.single_eq_same,lp.coeFn_zero,Pi.zero_apply,one_ne_zero] at e
  intro U Q P
  let t := β-∑ i,u i
  have ht : 0<t := sub_pos.mpr hu.2
  have sumHeat : Summable (fun j : U.index => exp (-t*U.energy j)) := by
    change Summable (fun j : FreeOccupation => CARTrace.boltzmann t d m (freeOccupationEquiv.symm j))
    exact freeOccupationEquiv.symm.summable_iff.mpr (CARTrace.boltzmann_summable ht hd hm)
  have nuclear : NuclearCost U.index P (∑' i, exp (-t*U.energy i)) :=
    heat_nuclear U.basis P U.energy t
      (spectralHeat_eigen U.basis U.energy U.cost_nonnegative U.energy_lower ht.le) sumHeat
  choose A pos sum mode using (fun i : Fin n =>
    occupation_mode_series T hd hm hβ hr g J hM hJ K cols (hu.1 i))
  obtain ⟨sm,eq⟩ := nuclear_word_mode_sum nuclear U.basis A pos
  simp_rw [sum] at eq
  exact ⟨A,mode,sm,eq⟩

end UV.ThermalPair.Smeared.Interaction

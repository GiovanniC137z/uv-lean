import UV.ThermalPairReadoutFactor
import UV.ThermalPairInteractionStanding
import UV.ThermalPairModeTrace
import UV.ThermalPairProjectedRealization

/-! Exact Wick evaluation of the photon factor in each physical magnetic
mode word of the realized cubic-box Gibbs expansion. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared Smeared.Interaction
open scoped NNReal

/-- The insertion order is that of the Duhamel product. -/
def timedAssignment {n : ℕ} (a : Fin n → MaxwellMode) (u : Fin n → ℝ)
    (hu : ∀ i, 0≤u i) : List TimedReadout :=
  List.ofFn (fun i => (a i,⟨u i,hu i⟩))

theorem timedAssignment_duration {n : ℕ} (a : Fin n → MaxwellMode) (u : Fin n → ℝ)
    (hu : ∀ i, 0≤u i) : (readoutDuration (timedAssignment a u hu):ℝ)=∑ i,u i := by
  simp [timedAssignment,readoutDuration,List.map_ofFn,List.sum_ofFn,NNReal.coe_sum]

private theorem separates_word {d : ℝ} (hd : 0<d) (m r : ℝ) :
    ∀ {n : ℕ} (A B : Fin n → CARTrace.Op) (a : Fin n → MaxwellMode) (u : Fin n → ℝ)
      (hu : ∀ i, 0≤u i),
      (∀ i, Separates (A i) (B i) (magneticReadout hd r (a i)*freeHeat (hu i) d m)) →
      Separates (Duhamel.word A) (Duhamel.word B) (readoutWord hd m r (timedAssignment a u hu)) := by
  intro n
  induction n with
  | zero =>
    intro A B a u hu h
    exact separates_one
  | succ n ih =>
    intro A B a u hu h
    simp only [Duhamel.word,timedAssignment,List.ofFn_succ,readoutWord,List.map_cons,List.prod_cons]
    exact separates_mul (h 0) (ih _ _ _ _ _ (fun i => h i.succ))

/-- The charged trace in the photon vacuum fiber, multiplied by the
free photon partition and the Wick value for the same timed modes. -/
def modeWickCoefficient (d m r g : ℝ) (J : MaxwellMode → CARTrace.Op)
    {β : ℝ} {n : ℕ} {u : Fin n → ℝ} (hu : u∈Duhamel.simplex n β)
    (a : Fin n → MaxwellMode) : ℂ :=
  let H := CARTrace.freeHeat (sub_nonneg.mpr hu.2.le) d m
  let B := Duhamel.word (fun i => ((g:ℂ) • J (a i))*CARTrace.freeHeat (hu.1 i).le d m)
  let Zp := ∑' p : PhotonOccupation, (CARTrace.boltzmann β d m (∅,p):ℂ)
  let w := timedAssignment a u (fun i => (hu.1 i).le)
  ((∑' S : ChargedOccupation, ((H*B) (CARTrace.ket (S,0))) (S,0))*Zp)*readoutWick β d r w

/-- A fixed assignment of genuine, heat-regularized standing modes has
the exact product of the charged-current trace and the ordered Wick
value. Its photon normalization is the free photon Gibbs partition. -/
theorem physical_mode_word_wick {β d m r : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) (g : ℝ)
    (J : MaxwellMode → CARTrace.Op) (hf : ∀ j, Fiber (J j)) (hself : ∀ j, (J j).adjoint=J j)
    {n : ℕ} (a : Fin n → MaxwellMode) {u : Fin n → ℝ} (hu : u∈Duhamel.simplex n β)
    (A : Fin n → CARTrace.Op)
    (hA : ∀ i v, ∃ hv : CARTrace.freeHeat (hu.1 i).le d m v∈domain d,
      A i v = term hd r g J ⟨CARTrace.freeHeat (hu.1 i).le d m v,hv⟩ (a i)) :
    let H := CARTrace.freeHeat (sub_nonneg.mpr hu.2.le) d m
    Summable (fun z : JointOccupation => ‖((H*Duhamel.word A) (CARTrace.ket z)) z‖) ∧
      (∑' z : JointOccupation, ((H*Duhamel.word A) (CARTrace.ket z)) z)=
        modeWickCoefficient d m r g J hu a := by
  intro H
  let B := Duhamel.word (fun i => ((g:ℂ) • J (a i))*CARTrace.freeHeat (hu.1 i).le d m)
  let w := timedAssignment a u (fun i => (hu.1 i).le)
  have e : (readoutDuration w:ℝ)=∑ i,u i := timedAssignment_duration ..
  have hw : (readoutDuration w:ℝ)≤β := e.trans_le hu.2.le
  have h := photon_fiber_wick hβ hd hm r w hw
  have ht : freeHeat (sub_nonneg.mpr hw) d m = freeHeat (sub_nonneg.mpr hu.2.le) d m := by
    congr 1
    rw [e]
  rw [ht] at h
  have factor := separates_word hd m r A _ a u (fun i => (hu.1 i).le) (fun i =>
    physical_mode_separates (hu.1 i).le hd m r g (a i) J (hf (a i)) (hself (a i)) (A i) (hA i))
  obtain ⟨smooth,trace⟩ := trace_factor (sub_pos.mpr hu.2) hd hm _ B _ factor h.1
  refine ⟨smooth,?_⟩
  rw [trace,h.2,modeWickCoefficient,mul_assoc]

set_option maxHeartbeats 600000 in
/-- The full standing-mode resolution of the ordered cubic-box diagonal
has the photon Wick factor at each independent mode assignment. The
current projection retains the unit directions and normalized
standing waves of the physical interaction. -/
theorem cube_standing_mode_wick {L m κ r β : ℝ} (hL : 0<L) (hm : 0<m)
    (hκ : 0<κ) (hr : 0<r) (hβ : 0<β) (g : ℝ)
    (T : OccupationDynamics (2*π/L) m β 0) (K : CARTrace.Op) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let v := Cube.standingMode hd L
    let J := fun j => projection d (L^3) κ r (Cube.position L) Cube.direction (v j)
    let W := projectedInteraction (V := L^3) hd (pow_pos hL 3) hκ hr g
      (Cube.position L) Cube.direction v (Cube.standing_modes_orthonormal hd hL)
    let U := occupationInFreeBasis T hd hm hβ
    (∀ i, K (U.basis i)=((sqrt (1+(U.energy i+U.cost)))⁻¹:ℝ) •
      W ⟨U.basis i,U.photon (U.eigen i).choose⟩) →
    ∀ {n : ℕ} {u : Fin n → ℝ} (hu : u∈Duhamel.simplex n β),
      let F := modeWickCoefficient d m r g J hu
      Summable (fun a => ‖F a‖) ∧
        Duhamel.diagonalTrace U.basis
          (Duhamel.insertionWord (fun s => K.comp (occupationGraphHeat U s)) (occupationHeat U) β u) =
          ∑' a,F a := by
  intro d hd v J W U col n u hu F
  let H := CARTrace.freeHeat (sub_nonneg.mpr hu.2.le) d m
  let C := projectedInteractionBound (μ := Cube.measure L) d (L^3) κ r
  have hC : 0≤C := projectedInteractionBound_nonnegative d (L^3) κ r
  have hJ (j : MaxwellMode) : ‖J j‖≤C :=
    projection_norm hd (pow_pos hL 3) (mul_pos hκ hr) _ ((Cube.standing_modes_orthonormal hd hL).norm_eq_one j)
  have hf (j : MaxwellMode) : Fiber (J j) :=
    (projection_fibers hd (pow_pos hL 3) (mul_pos hκ hr) (Cube.position_measurable L)
      Cube.direction_measurable (v j)).1
  have hs (j : MaxwellMode) : (J j).adjoint=J j :=
    Cube.projected_real_selfadjoint (Cube.position L) Cube.direction (v j) (Cube.standing_mode_real hd L j)
  obtain ⟨A,hA,s,eq⟩ := occupation_word_mode_sum T hd hm hβ hr g J hC hJ K col hu
  have expr (a : Fin n → MaxwellMode) :
      Duhamel.diagonalTrace U.basis (occupationHeat U (β-∑ i,u i)*Duhamel.word (fun i => A i (a i)))=F a := by
    have applyMode (i : Fin n) (x : MatterOccupation) :
        ∃ hx : CARTrace.freeHeat (hu.1 i).le d m x∈domain d,
          A i (a i) x=term hd r g J ⟨CARTrace.freeHeat (hu.1 i).le d m x,hx⟩ (a i) := by
      obtain ⟨hx,e⟩ := hA i x
      have same : occupationHeat U (u i) = CARTrace.freeHeat (hu.1 i).le d m :=
        occupation_free_heat T hd hm hβ (hu.1 i).le
      change occupationHeat U (u i) x∈domain d at hx
      change ∀ j, A i j x=term hd r g J ⟨occupationHeat U (u i) x,hx⟩ j at e
      revert e hx
      rw [same]
      exact fun hx e => ⟨hx,e (a i)⟩
    have cal := (physical_mode_word_wick hβ hd hm g J hf hs a hu (fun i => A i (a i)) applyMode).2
    have same : occupationHeat U (β-∑ i,u i)=H := occupation_free_heat T hd hm hβ (sub_nonneg.mpr hu.2.le)
    rw [same]
    change Duhamel.diagonalTrace comparisonBasis (H*Duhamel.word (fun i => A i (a i)))=_
    rw [free_basis_diagonal]
    exact cal
  let G (a : Fin n → MaxwellMode) :=
    Duhamel.diagonalTrace U.basis (occupationHeat U (β-∑ i,u i)*Duhamel.word (fun i => A i (a i)))
  have e (a : Fin n → MaxwellMode) : G a=F a := expr a
  change Summable (fun a => ‖G a‖) at s
  change Duhamel.diagonalTrace U.basis
    (Duhamel.insertionWord (fun s => K.comp (occupationGraphHeat U s)) (occupationHeat U) β u) = ∑' a,G a at eq
  simpa only [e] using And.intro s eq

end UV.ThermalPair.PhotonTrace

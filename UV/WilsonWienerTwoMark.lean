import UV.WilsonWienerAveragedTrace

/-! A fixed transverse two-photon test distinguishes the two orders
of integration with the very same physical oriented Wilson loop. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus MeasureTheory AddCircle
open scoped Matrix.Norms.L2Operator ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The unshifted matrix of the actual oriented two-mark term on the
period cell. Its charged translation character is supplied by its length
Fourier coefficient at the negative signed shift. -/
def twoMarkIntegrand (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (j : Fin 4) (s : Bool)
    (p k : Frequency) (x : LengthTorus) : DiracMatrix :=
  let h := cellLength x
  let l := (wilsonHopSign s:ℝ)*h j
  let S := ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹
  let spin := wilsonVisitSpin j (wilsonHopSign s) (h j) w
  (preparedVacuum m w ρ x:ℂ) • (S*(((-Complex.I)^2*wilsonSegmentMark (p j) l*wilsonSegmentMark (-(p j)) l) • spin))

private theorem two_mark_estimates {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (j : Fin 4) (s : Bool) (p : Frequency) :
    (∀ k, Continuous (twoMarkIntegrand m w ρ j s p k)) ∧
    (∑' k : Frequency, ENNReal.ofReal ‖mFourierCoeff (twoMarkIntegrand m w ρ j s p k)
      (Pi.single j (-(wilsonHopSign s*k j)))‖)<⊤ := by
  classical
  obtain ⟨R,C,_,_,hC,free⟩ := all_mode_wiener hm hw
  obtain ⟨U,L,D,E,ru,rl,_,_,vertex⟩ := marked_vertex_budget w
  obtain ⟨B,vac⟩ := prepared_vacuum_symbol hm hw ρ sm supp
  let P := fun i : Fin 2 => if i=0 then p else -p
  let S := fun (k : Frequency) (x : LengthTorus) =>
    ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+extensionHop R w k x)⁻¹
  let v := markedVertex U L w j s 0 P
  let V := fun x => realSpin (preparedVacuum m w ρ x)*v x
  have hv := vac.product (vertex j s 0 P)
  have matchTerm (k x) : S k x*V x=twoMarkIntegrand m w ρ j s p k x := by
    let h := cellLength x
    have lift := (cell_read x).2
    by_cases box : ∀ i,h i∈Icc (1:ℝ) 2
    · have us : S k x=((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹ :=
        (congrArg (S k) lift).symm.trans ((free k).1 h box)
      have vs := marked_vertex_on_box ru rl w j s (0:Frequency) P h (box j)
      change v (lengthPoint h)=_ at vs
      rw [lift] at vs
      simp only [Pi.zero_apply,mul_zero,wilsonMarkCharacter,Int.cast_zero,zero_mul,Complex.exp_zero,
        mul_one,Fin.prod_univ_two,P,if_true,show (1:Fin 2)≠0 by decide,if_false,Pi.neg_apply] at vs
      dsimp only [V]
      rw [vs,us]
      simp only [twoMarkIntegrand,h,realSpin,smul_mul_assoc,one_mul,mul_smul_comm,mul_assoc]
      exact smul_comm _ _ _
    · obtain ⟨i,out⟩ := not_forall.mp box
      have z : ρ i (cellLength x i)=0 := Function.notMem_support.mp (fun nz => out (supp i nz))
      have zero : preparedVacuum m w ρ x=0 := by
        unfold preparedVacuum
        exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) z) _
      simp only [V,twoMarkIntegrand,zero,realSpin,Complex.ofReal_zero,zero_smul,zero_mul,mul_zero]
  constructor
  · intro k
    rw [← funext (matchTerm k)]
    exact (((free k).2.1).product hv).continuous
  have bd := averaged_line_finite (S:=S) hm hw hC.le hv j (!s) (fun k => (free k).2.2)
  change (∑' k : Frequency,ENNReal.ofReal ‖mFourierCoeff (fun x => S k x*V x)
    (Pi.single j (if !s then k j else -(k j)))‖)<⊤ at bd
  cases s <;> simpa only [funext (matchTerm _),wilsonHopSign,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,neg_neg] using bd

theorem averaged_two_mark {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (j : Fin 4) (s : Bool) (p : Frequency) :
    (∑' k : Frequency, ENNReal.ofReal ‖mFourierCoeff (twoMarkIntegrand m w ρ j s p k)
      (Pi.single j (-(wilsonHopSign s*k j)))‖)<⊤ :=
  (two_mark_estimates hm hw ρ sm supp j s p).2

/-- Absolute charged-momentum convergence of the trace of the actual oriented hop
carrying both marks, averaged against the full four-length preparation.
The measure is normalized Haar on the length cell of period 2π. -/
theorem averaged_two_mark_trace {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (j : Fin 4) (s : Bool) (p : Frequency) :
    (∑' k : Frequency, ENNReal.ofReal ‖∫ x : LengthTorus,
      wilsonMarkCharacter (wilsonHopSign s*k j) (cellLength x j) *
        (twoMarkIntegrand m w ρ j s p k x).trace‖)<⊤ := by
  obtain ⟨regular,finite⟩ := two_mark_estimates hm hw ρ sm supp j s p
  let F := twoMarkIntegrand m w ρ j s p
  let q := fun k : Frequency => (Pi.single j (-(wilsonHopSign s*k j)) : Frequency)
  let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  have character (k : Frequency) (x : LengthTorus) :
      mFourier (-(q k)) x = wilsonMarkCharacter (wilsonHopSign s*k j) (cellLength x j) := by
    have ix : -(q k) = Pi.single j (wilsonHopSign s*k j) := by
      simp [q,← Pi.single_neg]
    calc
      _ = mFourier (Pi.single j (wilsonHopSign s*k j)) (lengthPoint (cellLength x)) := by rw [ix,(cell_read x).2]
      _ = _ := by simp only [length_axis_character,wave_on_lengthPoint,wilsonMarkCharacter,
        Complex.ofReal_mul,Complex.ofReal_intCast]
  have read (k) :
      (∫ x : LengthTorus, wilsonMarkCharacter (wilsonHopSign s*k j) (cellLength x j) * (F k x).trace) =
        (mFourierCoeff (F k) (q k)).trace := by
    have ig : Integrable (fun x => mFourier (-(q k)) x • F k x) :=
      ((mFourier (-(q k))).continuous.smul (regular k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change _ = tr (∫ x, mFourier (-(q k)) x • F k x)
    rw [←tr.integral_comp_comm ig]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [map_smul,character,tr,LinearMap.coe_toContinuousLinearMap',
      Matrix.traceLinearMap_apply,smul_eq_mul]
  change (∑' k : Frequency, ENNReal.ofReal ‖∫ x : LengthTorus, wilsonMarkCharacter
    (wilsonHopSign s*k j) (cellLength x j) * (F k x).trace‖)<⊤
  simp_rw [read]
  calc
    _ ≤ ∑' k, (4:ℝ≥0∞)*ENNReal.ofReal ‖mFourierCoeff (F k) (q k)‖ := by
      apply ENNReal.tsum_le_tsum
      intro k
      simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal (wilson_trace_le_opnorm (mFourierCoeff (F k) (q k)))
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (by norm_num) finite

end UV.WilsonWiener

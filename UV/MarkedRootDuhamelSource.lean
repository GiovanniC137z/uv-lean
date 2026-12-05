import UV.MarkedRootDuhamelExpand

/-! The finite signed root trace and its normalized physical simplex
coefficient, identified with the exact absolute sewing terms. -/

noncomputable section
open MeasureTheory Set Real UV.SectorPlane
namespace UV.MarkedRoot.OrderedAction

variable {b : NormalReciprocalBasis} {ι : Type*} [Fintype ι]

/-- Restrict the incoming ghost slot to the single scalar component;
the vector trace retains every slot. -/
def rawStatistics (v : Bool) (s : Slot) : ℝ :=
  if v then 1/2 else if s=none then -1 else 0

theorem statistics_eq_raw_sum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : ℝ → Bool → Slot → M) :
    statistics F = ∑ σ : Bool, ∑ v : Bool, ∑ s : Slot, rawStatistics v s • F (rootDirection σ) v s := by
  classical
  have hv (σ : ℝ) : (∑ s : Slot, rawStatistics true s • F σ true s) = (1/2:ℝ) • ∑ s, F σ true s := by
    simp [rawStatistics,Finset.smul_sum]
  have hg (σ : ℝ) : (∑ s : Slot, rawStatistics false s • F σ false s) = - F σ false none := by
    rw [Finset.sum_eq_single none]
    · simp [rawStatistics]
    · intro s _ hs; simp [rawStatistics,hs]
    · simp
  simp only [Fintype.sum_bool,rootDirection,hv,hg,statistics]
  abel

theorem closedPhotonWords_raw_paths {n : ℕ} (A : Probes b ι) (a : OSFourSpace) (r : ℝ)
    (τ : Fin (n+1) → ℝ) (k : NormalReciprocalLattice b) (d : ℕ) :
    closedPhotonWords A r ⟨a,τ (Fin.last n),List.ofFn fun j : Fin n => τ j.castSucc,k,d⟩ =
      ∑ σ : Bool, ∑ v : Bool, ∑ s : Slot, ∑ c : RawPath ι n,
        MonoidAlgebra.single (rawWord c) (if rawDegree c = d then
          rawStatistics v s * rawWeight A (rootDirection σ • a) r (rootDirection σ) v τ
            (diagonalData (k,s)) (k,s) c else 0) := by
  classical
  rw [closedPhotonWords,statistics_eq_raw_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro s _
  simp only [photonRoutes_raw_paths,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finsupp.smul_single]
  split <;> simp

variable {I L : ℕ} {H : Type*} [Fintype H] [DecidableEq H] (W : DuhamelWords I L H)

def DuhamelWords.rawPath (i : Fin L) : RawPath (End I H) (W.labels i).length :=
  fun j => ((W.labels i).get j,W.slots i j.succ)

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.raw_state_eq (A : Probes b (End I H)) (i : Fin L)
    (k : NormalReciprocalLattice b) (j : Fin ((W.labels i).length+1)) :
    rawState A (k,W.slots i 0) (W.rawPath i) j = (W.carrierIndex A i j k,W.slots i j) := by
  have h : rawLabels (W.rawPath i) = W.labels i := List.ofFn_get _
  simp only [rawState,h,DuhamelWords.carrierIndex]
  congr 1
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [rawSlots,DuhamelWords.rawPath]

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.raw_weight_eq (A : Probes b (End I H)) (a : OSFourSpace) (r : ℝ)
    (i : Fin L) (k : NormalReciprocalLattice b) (t : ℝ)
    (w : Fin ((W.labels i).length+1) → ℝ) :
    rawWeight A (rootDirection (W.root i) • a) r (rootDirection (W.root i)) (W.vector i)
      (fun j => t*w j) (diagonalData (k,W.slots i 0)) (k,W.slots i 0) (W.rawPath i) =
    W.closureWeight A i k * (∏ j,W.orderedVertex A a r i k j) * W.heatProduct A a i k t w := by
  simp only [rawWeight,W.raw_state_eq,DuhamelWords.rawPath,DuhamelWords.orderedVertex,
    DuhamelWords.closureWeight,DuhamelWords.heatProduct,Finset.prod_mul_distrib,Fin.prod_univ_castSucc]
  ring

omit [Fintype H] [DecidableEq H] in
/-- The normalized physical simplex density of each signed, closed
component coincides with the actual assembled coefficient before pairing. -/
theorem DuhamelWords.raw_normal_component_eq (A : Probes b (End I H)) (a : OSFourSpace)
    (r : ℝ) (i : Fin L) (k : NormalReciprocalLattice b) (t : ℝ)
    (w : Fin ((W.labels i).length+1) → ℝ)
    (hg : W.vector i=false → W.slots i 0=none) :
    rawStatistics (W.vector i) (W.slots i 0) *
      (t^(W.labels i).length / ((W.labels i).length.factorial:ℝ)) *
      (exp (-r^2/t)/(2*π*t^2)) *
      rawWeight A (rootDirection (W.root i) • a) r (rootDirection (W.root i)) (W.vector i)
        (fun j => t*w j) (diagonalData (k,W.slots i 0)) (k,W.slots i 0) (W.rawPath i) =
      W.loopConstant i * W.closureWeight A i k * (∏ j,W.orderedVertex A a r i k j) *
        (((t ^ (W.labels i).length / t^2) * exp (-r^2/t)) * W.heatProduct A a i k t w) := by
  rw [W.raw_weight_eq]
  have hs : rawStatistics (W.vector i) (W.slots i 0) = if W.vector i then 1/2 else -1 := by
    cases h : W.vector i
    · simp [rawStatistics,hg h]
    · simp [rawStatistics]
  rw [hs]
  unfold DuhamelWords.loopConstant
  ring

open private modes rows row_energy from UV.MarkedRootBasisTrace

theorem basis_trace_summable (b : NormalReciprocalBasis) (a : OSFourSpace) {t : ℝ} (ht : 0<t) :
    Summable (fun k : NormalReciprocalLattice b => exp (-t*‖(k:OSFourSpace)+a‖^2)) := by
  apply ((modes b).summable_iff).mp
  have hs := (skew_trace_modes (rows b a) [] ht).1
  simpa only [Function.comp_apply, row_energy] using hs

/-- The zero-field Hessian coefficient sums to the exact vacuum heat trace
for both opposite holonomy roots, not a substituted scalar vacuum. -/
theorem actual_unperturbed_trace (A : Probes b ι) (a : OSFourSpace) (r t : ℝ) (ht : 0<t) :
    (∑' k : NormalReciprocalLattice b, (closedJet A a r t [] k).coeff 0) = basisTrace b a t := by
  have he : (∑' k : NormalReciprocalLattice b, exp (-t*‖(k:OSFourSpace)-a‖^2)) =
      ∑' k : NormalReciprocalLattice b,exp (-t*‖(k:OSFourSpace)+a‖^2) := by
    rw [←(Equiv.neg (NormalReciprocalLattice b)).tsum_eq
      (fun k : NormalReciprocalLattice b => exp (-t*‖(k:OSFourSpace)-a‖^2))]
    apply tsum_congr
    intro k
    simp only [Equiv.neg_apply,Submodule.coe_neg]
    rw [show -(k:OSFourSpace)-a = -((k:OSFourSpace)+a) by abel,norm_neg]
  simp_rw [unperturbed_multiplicity]
  rw [tsum_mul_left, (basis_trace_summable b a ht).tsum_add
      (by simpa only [sub_eq_add_neg] using basis_trace_summable b (-a) ht),he,basisTrace]
  ring

/-- Free normalization is exactly the weighted density of the actual
normalized ground mode, with the weaker non-strict equality budget allowed
for the free weight alone. Failure of this criterion means nonintegrability. -/
theorem actual_ground_normalization_criterion (b : NormalReciprocalBasis) (a : OSFourSpace)
    {d : ℝ} (hd : 1<d) (J : UV.HeatLinkGround.Charge) :
    let f := (UV.HeatLinkGround.lowest hd J).u
    IntegrableOn (fun r => exp (freeLog (basisTrace b a) r)*f r^2) (Ioc 0 1) ↔
      6 < d-1 ∨ (d-1=6 ∧ 3*torusVolume b/(16*π^3) ≤ 2*UV.HeatLinkGround.charge J/(d-1)) := by
  intro f
  let G := UV.HeatLinkGround.lowest hd J
  have hq := zero_lt_one.trans_le (UV.HeatLinkGround.charge_ge_one J)
  have h := basis_radial_threshold b a hd hq f G.gradient G.continuous.continuousOn G.zero G.positive G.first G.second 0
  simp only [show (0:ℝ) < d+1 by linarith, and_true] at h
  rw [show (fun r => exp (freeLog (basisTrace b a) r)*f r^2) = weighted (freeLog (basisTrace b a)) f 0 by
    funext r; simp [weighted,mul_comm],h]
  exact or_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => h.elim le_of_lt (fun x => le_of_eq x.symm),
    fun h => h.lt_or_eq.imp id Eq.symm⟩)

end UV.MarkedRoot.OrderedAction

import UV.CTFinishPrepared

/-! The charged open line uses the inverse itself, with both external
phase factors. No trace, interpolation or on-site subtraction occurs.
All finite sections beyond the reachable modes have identical jets. -/

noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

theorem ct_inverse_phase_jet {D : P → Mat} {a : P → ℂ}
    (hD : ContDiff ℝ ∞ D) (ha : ContDiff ℝ ∞ a) (us : List P) {x : P} (hu : IsUnit (D x)) :
    ctJet us (fun y => a y • (D y)⁻¹) x =
      (CTVariation.mixed us).eval D (fun y => a y • (1:Mat)) x := by
  induction us generalizing x with
  | nil => simp [ctJet,CTVariation.mixed,CTVariation.eval]
  | cons u us ih =>
    have hd := (CTVariation.mixed us).derivative hD (show ContDiff ℝ ∞ (fun y => a y • (1:Mat)) from
      (((ContinuousLinearMap.toSpanSingleton ℂ (1:Mat)).restrictScalars ℝ).contDiff.comp ha)) hu u
    have hc : Continuous (fun t : ℝ => D (x+t • u)) := hD.continuous.comp (by fun_prop)
    have h0 : IsUnit (D (x+(0:ℝ) • u)) := by simpa only [zero_smul,add_zero] using hu
    have hU : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (D (x+t • u)) := hc.continuousAt (Units.isOpen.mem_nhds h0)
    exact (hd.congr_of_eventuallyEq (hU.mono fun _ ht => ih ht)).deriv

namespace CTShift
variable {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ} (U : CTShift H m r P K)

/-- One last free propagator at the external momentum, with the
remaining labels differentiating the two endpoint phases. -/
def openRoute (a : P → ℂ) (s : Q) (x : RootMomentum) : CTVariation P → K → K → Mat
  | .root vs, i, j => U.green i s x * (ctJet vs a 0 • (if i=j then 1 else 0))
  | .insert v vs w, i, j =>
    ∑ k ∈ U.steps v vs i, U.green i s x * ctJet (v::vs) (U.D i k s x) 0 * openRoute a s x w k j
  | .add b c, i, j => openRoute a s x b i j + openRoute a s x c i j
  | .neg b, i, j => -openRoute a s x b i j

theorem open_block (hm : 0 < m) (S : Finset K) (s : Q) (x : RootMomentum)
    (a : P → ℂ) (ha : ContDiff ℝ ∞ a)
    (w : CTVariation P) (i j : ↥S) (hs : U.needed w i ⊆ S) :
    ctBlock (w.eval (U.restrictD S s x) (fun y => a y • 1) 0) i j =
      U.openRoute a s x w i j := by
  have hd := (U.inverse hm S s x).2
  induction w generalizing i with
  | root vs =>
    rw [CTVariation.eval,hd,ct_block_left,ctJet_amp ha,openRoute]
    congr 1
    ext b c
    by_cases h : i=j
    · subst j
      simp [ctBlock,Matrix.one_apply]
    · have ne : (i:K) ≠ (j:K) := fun h' => h (Subtype.ext h')
      simp [ctBlock,h,ne]
  | neg b hb => exact congrArg Neg.neg (hb i hs)
  | add b c hb hc =>
    rw [needed,Finset.union_subset_iff] at hs
    exact congrArg₂ (· + ·) (hb i hs.1) (hc i hs.2)
  | insert v vs b hb =>
    rw [needed,Finset.insert_subset_iff,Finset.union_subset_iff] at hs
    rw [CTVariation.eval,ct_block_mul,openRoute]
    let F := fun k => U.green i s x * ctJet (v::vs) (U.D i k s x) 0 * U.openRoute a s x b k j
    have hz (k : K) (hk : k ∉ U.steps v vs i) : ctJet (v::vs) (U.D i k s x) 0 = 0 :=
      U.support v vs i k hk s x
    have he : ∑ k ∈ U.steps v vs i, F k = ∑ k ∈ S, F k :=
      Finset.sum_subset hs.2.1 fun k _ hk => by simp only [F,hz k hk,mul_zero,zero_mul]
    rw [he,Finset.sum_subtype S (p := fun k => k ∈ S) (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro k _
    rw [hd,ct_block_left]
    have he' : ctBlock (ctJet (v::vs) (U.restrictD S s x) 0) i k =
        ctJet (v::vs) (U.D i k s x) 0 :=
      ct_merge_block (M := fun a b : ↥S => U.D a b s x) (fun a b => U.smoothD a b s x) _ _ i k
    rw [he']
    by_cases hk : (k:K) ∈ U.steps v vs i
    · have hs' : U.needed b k ⊆ S := fun _ h => hs.2.2 (Finset.mem_biUnion.mpr ⟨k,hk,h⟩)
      rw [hb k hs']
    · simp only [F,hz k hk,mul_zero,zero_mul]

/-- Exact cofinal stabilization, simultaneously in the photon transfers,
the charged root and smooth endpoint factors. -/
theorem open_stabilize (hm : 0 < m) (us : List P) (i j : K) :
    ∀ᶠ S : Finset K in atTop, ∃ hi : i ∈ S, ∃ hj : j ∈ S,
      ∀ (s : Q) (x : RootMomentum) (a : P → ℂ), ContDiff ℝ ∞ a →
        ctBlock (ctJet us (fun y => a y • (U.restrictD S s x y)⁻¹) 0) ⟨i,hi⟩ ⟨j,hj⟩ =
          U.openRoute a s x (.mixed us) i j := by
  filter_upwards [eventually_ge_atTop (insert i (insert j (U.needed (.mixed us) i)))] with S hs
  change insert i (insert j (U.needed (.mixed us) i)) ⊆ S at hs
  rw [Finset.insert_subset_iff,Finset.insert_subset_iff] at hs
  refine ⟨hs.1,hs.2.1,fun s x a ha => ?_⟩
  have hD : ContDiff ℝ ∞ (U.restrictD S s x) :=
    ct_merge_smooth (M := fun l k : ↥S => U.D l k s x) (fun l k => U.smoothD l k s x)
  rw [ct_inverse_phase_jet hD ha us (U.inverse hm S s x).1]
  exact U.open_block hm S s x a ha _ _ _ hs.2.2

end CTShift
end UV.SectorPlane

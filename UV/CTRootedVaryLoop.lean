import UV.CTRootedVaryModes

/-! One charged circulation with many independently varying observed
modes. Uniformity survives every position in the mixed derivative. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

variable {R : Type*}

def CTMovingBound (f : Q → R → RootMomentum → ℂ) :=
  ∃ M : ℝ, ∀ y s, Integrable (f y s) ∧ (∫ x, ‖f y s x‖) ≤ M

namespace CTMovingBound

variable {f g : Q → R → RootMomentum → ℂ}

theorem add (hf : CTMovingBound f) (hg : CTMovingBound g) :
    CTMovingBound (fun y s x => f y s x + g y s x) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,fun y s => ⟨(hA y s).1.add (hB y s).1,?_⟩⟩
  apply (integral_mono ((hA y s).1.add (hB y s).1).norm
      ((hA y s).1.norm.add (hB y s).1.norm) (fun x => norm_add_le _ _)).trans
  simp only [Pi.add_apply]
  rw [integral_add (hA y s).1.norm (hB y s).1.norm]
  exact add_le_add (hA y s).2 (hB y s).2

theorem scale (hf : CTMovingBound f) (a : Q → ℝ) {M : ℝ} (h : ∀ y, |a y| ≤ M) :
    CTMovingBound (fun y s x => a y • f y s x) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨M*A,fun y s => ⟨(hA y s).1.fun_smul (a y),?_⟩⟩
  simp only [norm_smul,Real.norm_eq_abs,integral_const_mul]
  exact mul_le_mul (h y) (hA y s).2 (integral_nonneg fun _ => norm_nonneg _) ((abs_nonneg _).trans (h y))

end CTMovingBound

variable [MeasurableSpace R] [Nonempty ι]

theorem CTRootedSource.varying_bound (U : CTRootedSource R P K) (H : RootedHopping ι)
    {m : ℝ} (hm : 0<m) (k : K) (X : ThinCurrentPlane)
    {r : R → ℝ} (hr : Measurable r) (hI : ∀ s, r s ∈ Set.Icc (0:ℝ) 1)
    (l : List P) (us : List (Q → P)) (hu : ∀ u ∈ us, CTMoving u) :
    CTMovingBound (fun y s x => U.bareCoefficient H m (l ++ us.map (fun u => u y)) k X s x (r s)) := by
  induction us generalizing l with
  | nil =>
    obtain ⟨M,h⟩ := (ct_loop_bounds hm hr
      (fun s => by rw [abs_of_nonneg (hI s).1]; exact (hI s).2)
      (U.bare_words H hm hr hI l k X)).2
    simp only [List.map_nil,List.append_nil]
    exact ⟨M,fun _ => h⟩
  | cons u us ih =>
    have next := fun l => ih l (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    have hv := hu u List.mem_cons_self
    clear ih hu
    induction hv with
    | fixed v =>
      simpa only [List.append_assoc,List.singleton_append,List.map_cons] using next (l ++ [v])
    | @add f g _ _ hf hg =>
      have he (y : Q) (s : R) (x : RootMomentum) :
          U.bareCoefficient H m (l ++ (f y+g y)::(us.map (fun u => u y))) k X s x (r s) =
          U.bareCoefficient H m (l ++ f y::(us.map (fun u => u y))) k X s x (r s) +
          U.bareCoefficient H m (l ++ g y::(us.map (fun u => u y))) k X s x (r s) := by
        simpa only [one_smul] using U.bare_linear H hm k X s x (hI s) l
          (us.map (fun u => u y)) (f y) (g y) 1 1
      simp only [List.map_cons,he]
      exact hf.add hg
    | @scale f a M h _ hf =>
      have he (y : Q) (s : R) (x : RootMomentum) :
          U.bareCoefficient H m (l ++ (a y • f y)::(us.map (fun u => u y))) k X s x (r s) =
          a y • U.bareCoefficient H m (l ++ f y::(us.map (fun u => u y))) k X s x (r s) := by
        simpa only [zero_smul,add_zero] using U.bare_linear H hm k X s x (hI s) l
          (us.map (fun u => u y)) (f y) (f y) (a y) 0
      simp only [List.map_cons,he]
      exact hf.scale a h

end UV.SectorPlane

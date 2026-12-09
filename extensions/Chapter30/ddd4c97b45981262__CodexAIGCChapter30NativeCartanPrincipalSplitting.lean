import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! Homework 23(2c), actual insertion and wedge by a normalized
connection one-form, and the unique horizontal/vertical splitting. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold
open ContinuousAlternatingMap

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev NativeAlt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E [⋀^Fin k]→L[ℝ] ℝ

/-- Wedge by a real covector, with the usual signed shuffle normalization. -/
def wedgeCovector {k : ℕ} (θ : E →L[ℝ] ℝ) (β : NativeAlt E k) : NativeAlt E (k+1) :=
  alternatizeUncurryFin (θ.smulRight β)

theorem wedgeCovector_apply {k : ℕ} (θ : E →L[ℝ] ℝ) (β : NativeAlt E k)
    (v : Fin (k+1) → E) :
    wedgeCovector θ β v = ∑ i : Fin (k+1), (-1 : ℝ)^i.val * (θ (v i) * β (i.removeNth v)) := by
  simp [wedgeCovector, alternatizeUncurryFin_apply]

/-- Horizontality, phrased in every degree, including degree zero. -/
def HorizontalAt {k : ℕ} (ξ : E) (α : NativeAlt E k) : Prop :=
  ∀ (v : Fin k → E) (i : Fin k), v i = ξ → α v = 0

theorem horizontal_succ_iff {k : ℕ} (ξ : E) (α : NativeAlt E (k+1)) :
    HorizontalAt ξ α ↔ α.curryLeft ξ = 0 := by
  constructor
  · intro h
    ext v
    rw [curryLeft_apply_apply]
    exact h _ 0 (Matrix.cons_val_zero _ _)
  · intro h v i hi
    have hv : i.insertNth ξ (i.removeNth v) = v :=
      Fin.insertNth_eq_iff.mpr ⟨hi.symm,rfl⟩
    rw [← hv, map_insertNth, ← curryLeft_apply_apply, h]
    simp

theorem insertion_horizontal {k : ℕ} (ξ : E) (α : NativeAlt E (k+1)) :
    HorizontalAt ξ (α.curryLeft ξ) := by
  intro v i hi
  rw [curryLeft_apply_apply]
  refine α.map_eq_zero_of_eq (i := 0) (j := i.succ) _ ?_ ?_
  · simpa using hi.symm
  · exact (Fin.succ_ne_zero i).symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem removeNth_succ_keeps_first {k : ℕ} (ξ : E) (v : Fin k → E) (i : Fin k) :
    i.succ.removeNth (Matrix.vecCons ξ v) ⟨0,Nat.zero_lt_of_lt i.isLt⟩ = ξ := by
  let z : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have hz : z.castSucc < i.succ := Nat.zero_lt_succ _
  have hc : z.castSucc = 0 := rfl
  simp [Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ hz, z, hc]

theorem insert_wedge_horizontal {k : ℕ} (ξ : E) (θ : E →L[ℝ] ℝ) (hθ : θ ξ = 1)
    (β : NativeAlt E k) (hβ : HorizontalAt ξ β) :
    (wedgeCovector θ β).curryLeft ξ = β := by
  ext v
  rw [curryLeft_apply_apply, wedgeCovector_apply, Fin.sum_univ_succ]
  have hhead : (0 : Fin (k+1)).removeNth (Matrix.vecCons ξ v) = v := by
    funext i
    simp [Fin.tail]
  have hrest : ∑ i : Fin k, (-1 : ℝ)^(i.succ : ℕ) *
      (θ (Matrix.vecCons ξ v i.succ) * β (i.succ.removeNth (Matrix.vecCons ξ v))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hβ _ _ (removeNth_succ_keeps_first ξ v i), mul_zero, mul_zero]
  rw [hrest, add_zero, hhead]
  simp [hθ]

theorem decomposition_horizontal {k : ℕ} (ξ : E) (θ : E →L[ℝ] ℝ) (hθ : θ ξ = 1)
    (α : NativeAlt E (k+1)) :
    HorizontalAt ξ (α - wedgeCovector θ (α.curryLeft ξ)) := by
  apply (horizontal_succ_iff _ _).mpr
  ext v
  rw [curryLeft_apply_apply]
  change α (Matrix.vecCons ξ v) - wedgeCovector θ (α.curryLeft ξ) (Matrix.vecCons ξ v) = 0
  have h := congrArg (fun B : NativeAlt E k => B v)
    (insert_wedge_horizontal ξ θ hθ _ (insertion_horizontal ξ α))
  rw [curryLeft_apply_apply, curryLeft_apply_apply] at h
  rw [h, sub_self]

/-- Actual unique splitting, not an assumed horizontal decomposition. -/
theorem existsUnique_nativeSplit {k : ℕ} (ξ : E) (θ : E →L[ℝ] ℝ) (hθ : θ ξ = 1)
    (α : NativeAlt E (k+1)) :
    ∃! ab : NativeAlt E (k+1) × NativeAlt E k,
      HorizontalAt ξ ab.1 ∧ HorizontalAt ξ ab.2 ∧ α = ab.1 + wedgeCovector θ ab.2 := by
  refine ⟨(α - wedgeCovector θ (α.curryLeft ξ), α.curryLeft ξ),
    ⟨decomposition_horizontal ξ θ hθ α, insertion_horizontal ξ α, by simp⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,hα⟩
  have hc := congrArg (fun A : NativeAlt E (k+1) => A.curryLeft ξ) hα
  rw [curryLeft_add, _root_.add_apply, (horizontal_succ_iff _ _).mp ha, zero_add,
    insert_wedge_horizontal ξ θ hθ _ hb] at hc
  apply Prod.ext
  · change a = α - wedgeCovector θ (α.curryLeft ξ)
    rw [hc, hα]
    simp
  · exact hc.symm

/-- A horizontal alternating tensor cannot distinguish lifts differing
by arbitrary multiples of the vertical generator in each input. -/
theorem horizontal_congr_lifts {k : ℕ} (ξ : E) (α : NativeAlt E k) (h : HorizontalAt ξ α)
    (v w : Fin k → E) (hv : ∀ i, ∃ c : ℝ, v i = w i + c • ξ) :
    α v = α w := by
  induction k with
  | zero =>
    have he : v = w := funext (fun i => i.elim0)
    rw [he]
  | succ k ih =>
    let v' : Fin k → E := fun i => v i.succ
    let w' : Fin k → E := fun i => w i.succ
    have hconsv : Matrix.vecCons (v 0) v' = v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [v']
    have hconsw : Matrix.vecCons (w 0) w' = w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [w']
    have hc := (horizontal_succ_iff ξ α).mp h
    have h₀ : α.curryLeft (v 0) = α.curryLeft (w 0) := by
      obtain ⟨c,hc'⟩ := hv 0
      rw [hc', map_add, map_smul, hc, smul_zero, add_zero]
    have hh : HorizontalAt ξ (α.curryLeft (w 0)) := by
      intro z i hi
      rw [curryLeft_apply_apply]
      exact h _ i.succ (by simpa using hi)
    rw [← hconsv, ← hconsw, ← curryLeft_apply_apply, ← curryLeft_apply_apply, h₀]
    exact ih (α.curryLeft (w 0)) hh v' w' (fun i => hv i.succ)

end CannasHarness.Smooth.Ch30CartanPrincipal

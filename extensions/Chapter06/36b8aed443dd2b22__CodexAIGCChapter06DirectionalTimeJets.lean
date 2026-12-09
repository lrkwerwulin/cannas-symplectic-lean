import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Native repeated directional derivatives on closed time slabs

The genuine iterated within derivative along the constant time tangent
is the repeated directional operator. This operator commutes with any
other constant direction when the domain is approached through its
interior. The result handles mixed tangential jets at a closed endpoint
without an assumed smooth extension to an open time interval.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped ContDiff BigOperators

namespace CannasHarness.Smooth.Ch06DirectionalTimeJets

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The ordinary within derivative in one fixed direction. -/
def directionalWithin (s : Set E) (v : E) (f : E → F) (x : E) : F :=
  fderivWithin ℝ f s x v

/-- Repeated directional differentiation on the same original domain. -/
def repeatedWithin (s : Set E) (v : E) (n : ℕ) (f : E → F) : E → F :=
  (directionalWithin s v)^[n] f

theorem repeatedWithin_zero (s : Set E) (v : E) (f : E → F) :
    repeatedWithin s v 0 f = f := rfl

theorem repeatedWithin_succ (s : Set E) (v : E) (n : ℕ) (f : E → F) :
    repeatedWithin s v (n+1) f = directionalWithin s v (repeatedWithin s v n f) := by
  exact Function.iterate_succ_apply' _ _ _

private theorem directionalWithin_congr {s : Set E} {f g : E → F}
    (h : EqOn f g s) (v : E) : EqOn (directionalWithin s v f) (directionalWithin s v g) s := by
  intro x hx
  exact congrArg (fun D : E →L[ℝ] F => D v) (fderivWithin_congr h (h hx))

theorem directionalWithin_smooth {s : Set E} {f : E → F} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f s) (v : E) : ContDiffOn ℝ ∞ (directionalWithin s v f) s :=
  (hf.fderivWithin hs (by simp)).clm_apply contDiffOn_const

theorem repeatedWithin_smooth {s : Set E} {f : E → F}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) (v : E) (n : ℕ) :
    ContDiffOn ℝ ∞ (repeatedWithin s v n f) s := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [repeatedWithin_succ]
    exact directionalWithin_smooth hs ih v

theorem directionalWithin_postcomp {s : Set E} {f : E → F}
    (hs : UniqueDiffOn ℝ s) (hf : DifferentiableOn ℝ f s)
    (L : F →L[ℝ] G) (v : E) :
    EqOn (directionalWithin s v (L ∘ f)) (L ∘ directionalWithin s v f) s := by
  intro x hx
  change fderivWithin ℝ (L ∘ f) s x v = L (fderivWithin ℝ f s x v)
  have h := (L.hasFDerivAt.comp_hasFDerivWithinAt x
    (hf x hx).hasFDerivWithinAt).fderivWithin (hs x hx)
  exact congrArg (fun D : E →L[ℝ] G => D v) h

theorem repeatedWithin_postcomp {s : Set E} {f : E → F}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (L : F →L[ℝ] G) (v : E) (n : ℕ) :
    EqOn (repeatedWithin s v n (L ∘ f)) (L ∘ repeatedWithin s v n f) s := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [repeatedWithin_succ,repeatedWithin_succ]
    exact (directionalWithin_congr ih v).trans
      (directionalWithin_postcomp hs
        ((repeatedWithin_smooth hs hf v n).differentiableOn (by simp)) L v)

private theorem directionalWithin_swap {s : Set E} {f : E → F}
    (hs : UniqueDiffOn ℝ s) (hi : s ⊆ closure (interior s))
    (hf : ContDiffOn ℝ ∞ f s) (v w : E) :
    EqOn (directionalWithin s v (directionalWithin s w f))
      (directionalWithin s w (directionalWithin s v f)) s := by
  intro x hx
  let D := fderivWithin ℝ f s
  let evv : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  let evw : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F w
  have hD : ContDiffOn ℝ ∞ D s := hf.fderivWithin hs (by simp)
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h : IsSymmSndFDerivWithinAt ℝ f s x :=
    (hf x hx).isSymmSndFDerivWithinAt (by simpa using h2) hs (hi hx) hx
  calc
    directionalWithin s v (directionalWithin s w f) x =
        fderivWithin ℝ D s x v w :=
      directionalWithin_postcomp hs (hD.differentiableOn (by simp)) evw v hx
    _ = fderivWithin ℝ D s x w v := h.eq v w
    _ = directionalWithin s w (directionalWithin s v f) x :=
      (directionalWithin_postcomp hs (hD.differentiableOn (by simp)) evv w hx).symm

/-- The mixed normal/tangential derivatives at a genuine closed
endpoint commute because the actual second within derivative
of each preceding smooth field is symmetric. -/
theorem repeatedWithin_directionalWithin {s : Set E} {f : E → F}
    (hs : UniqueDiffOn ℝ s) (hi : s ⊆ closure (interior s))
    (hf : ContDiffOn ℝ ∞ f s) (v w : E) (n : ℕ) :
    EqOn (repeatedWithin s v n (directionalWithin s w f))
      (directionalWithin s w (repeatedWithin s v n f)) s := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [repeatedWithin_succ,repeatedWithin_succ]
    exact (directionalWithin_congr ih v).trans
      (directionalWithin_swap hs hi (repeatedWithin_smooth hs hf v n) v w)

/-- On the original closed domain, each pure jet is exactly the
genuine multilinear Fréchet derivative on copies of the direction. -/
theorem repeatedWithin_eq_iteratedFDerivWithin {s : Set E} {f : E → F}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) (v : E) (n : ℕ) :
    EqOn (repeatedWithin s v n f)
      (fun x => iteratedFDerivWithin ℝ n f s x (fun _ => v)) s := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [repeatedWithin_succ]
    intro x hx
    let ev : (E [×n]→L[ℝ] F) →L[ℝ] F :=
      ({ toFun := fun D => D (fun _ => v)
         map_add' := fun D D' => by simp only [ContinuousMultilinearMap.add_apply]
         map_smul' := fun c D => by simp only [ContinuousMultilinearMap.smul_apply,RingHom.id_apply] } :
        (E [×n]→L[ℝ] F) →ₗ[ℝ] F).mkContinuous (∏ _ : Fin n, ‖v‖)
          (fun D => by
            change ‖D (fun _ => v)‖ ≤ _
            simpa only [mul_comm] using D.le_opNorm (fun _ => v))
    have hn : (n : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)
    have hJ := hf.differentiableOn_iteratedFDerivWithin (m := n) hn hs
    calc
      directionalWithin s v (repeatedWithin s v n f) x =
          directionalWithin s v (ev ∘ iteratedFDerivWithin ℝ n f s) x :=
        directionalWithin_congr ih v hx
      _ = ev (directionalWithin s v (iteratedFDerivWithin ℝ n f s) x) :=
        directionalWithin_postcomp hs hJ ev v hx
      _ = _ := (iteratedFDerivWithin_succ_apply_left (fun _ => v)).symm

end CannasHarness.Smooth.Ch06DirectionalTimeJets

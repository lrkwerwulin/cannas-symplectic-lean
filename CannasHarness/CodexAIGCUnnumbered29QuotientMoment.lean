import CannasHarness.CodexAIGCUnnumbered29AmbientOrbit
import CannasHarness.CodexAIGCUnnumbered29Lemma293

/-! Chapter 29: the orbit-set quotient and its descended moment.
No manifold structure or symplectic form is asserted here. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
namespace CannasHarness.Delzant
variable {n d : ℕ}

private theorem ch29TorusProjection_mul (v : Fin d → Fin n → ℤ)
    (a b : Fin d → Circle) :
    torusProjection v (a * b) = torusProjection v a * torusProjection v b := by
  funext j
  simp only [torusProjection, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private theorem ch29TorusProjection_one (v : Fin d → Fin n → ℤ) :
    torusProjection v (1 : Fin d → Circle) = 1 := by
  funext j
  simp [torusProjection]

private theorem ch29DiagonalAction_mul (a b : Fin d → Circle) (z : Fin d → ℂ) :
    diagonalAction (a * b) z = diagonalAction a (diagonalAction b z) := by
  funext i
  simp [diagonalAction, mul_assoc]

private theorem ch29DiagonalAction_one (z : Fin d → ℂ) :
    diagonalAction (1 : Fin d → Circle) z = z := by
  funext i
  simp [diagonalAction]

/-- Two genuine points of the level are equivalent exactly when they
are carried to one another by the kernel of the actual torus map. -/
def ch29KernelOrbitSetoid (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    Setoid (zeroLevel v bounds) where
  r z w := ∃ a : Fin d → Circle, torusProjection v a = 1 ∧ diagonalAction a z.1 = w.1
  iseqv := by
    constructor
    · intro z
      exact ⟨1, ch29TorusProjection_one v, ch29DiagonalAction_one z.1⟩
    · rintro z w ⟨a,ha,he⟩
      refine ⟨a⁻¹, ?_, ?_⟩
      · have hh := ch29TorusProjection_mul v a⁻¹ a
        rw [inv_mul_cancel, ch29TorusProjection_one, ha, mul_one] at hh
        exact hh.symm
      · rw [← he, ← ch29DiagonalAction_mul, inv_mul_cancel, ch29DiagonalAction_one]
    · rintro z w u ⟨a,ha,he⟩ ⟨b,hb,hf⟩
      refine ⟨b*a, ?_, ?_⟩
      · rw [ch29TorusProjection_mul, hb, ha, mul_one]
      · rw [ch29DiagonalAction_mul, he, hf]

abbrev ch29KernelOrbitQuotient (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :=
  Quotient (ch29KernelOrbitSetoid v bounds)

/-- The unique original dual-coordinate point lifting the moment value
of a point in the actual level. -/
def ch29MomentRepresentative (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (z : zeroLevel v bounds) : Fin n → ℝ :=
  (show ambientMoment bounds z.1 ∈ range (dualProjection v) from z.2).choose

theorem ch29MomentRepresentative_spec (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (z : zeroLevel v bounds) :
    dualProjection v (ch29MomentRepresentative v bounds z) = ambientMoment bounds z.1 :=
  (show ambientMoment bounds z.1 ∈ range (dualProjection v) from z.2).choose_spec

/-- Descend the actual moment to the orbit set using dual injectivity. -/
def ch29OrbitQuotientMoment (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hs : Function.Surjective (ch28RealProjection v)) :
    ch29KernelOrbitQuotient v bounds → Fin n → ℝ :=
  Quotient.lift (ch29MomentRepresentative v bounds) (by
    rintro z w ⟨a, -, he⟩
    apply ch29DualProjection_injective v hs
    rw [ch29MomentRepresentative_spec, ch29MomentRepresentative_spec, ← he,
      ch29AmbientMoment_diagonalAction])

/-- The image of the actual descended moment on the orbit set is precisely
the original polytope in its dual coordinates. -/
theorem ch29OrbitQuotientMoment_range (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hs : Function.Surjective (ch28RealProjection v)) :
    range (ch29OrbitQuotientMoment v bounds hs) = halfspacePolytope v bounds := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    induction q using Quotient.inductionOn with
    | h z =>
      intro i
      change dualProjection v (ch29MomentRepresentative v bounds z) i ≤ bounds i
      rw [congrFun (ch29MomentRepresentative_spec v bounds z) i]
      exact sub_le_self _ (by positivity)
  · intro hx
    obtain ⟨z,hz,he⟩ := ch29Exists_zeroLevel_with_moment v bounds x hx
    refine ⟨Quotient.mk _ ⟨z,hz⟩, ?_⟩
    change ch29MomentRepresentative v bounds ⟨z,hz⟩ = x
    exact ch29DualProjection_injective v hs
      ((ch29MomentRepresentative_spec v bounds ⟨z,hz⟩).trans he)

/-- Act on a genuine level point by an ambient torus element. -/
def ch29DiagonalOnLevel (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (a : Fin d → Circle) (z : zeroLevel v bounds) : zeroLevel v bounds :=
  ⟨diagonalAction a z.1, (ch29DiagonalAction_preserves_zeroLevel v bounds a z.1).mpr z.2⟩

/-- Ambient action on the kernel orbit classes. -/
def ch29AmbientOnClasses (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (a : Fin d → Circle) : ch29KernelOrbitQuotient v bounds → ch29KernelOrbitQuotient v bounds :=
  Quotient.map (ch29DiagonalOnLevel v bounds a) (by
    rintro z w ⟨k,hk,he⟩
    refine ⟨k,hk,?_⟩
    change diagonalAction k (diagonalAction a z.1) = diagonalAction a w.1
    rw [← ch29DiagonalAction_mul, mul_comm k a, ch29DiagonalAction_mul, he])

/-- Different ambient lifts with the same projection act identically. -/
theorem ch29AmbientOnClasses_eq_of_projection_eq (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (a b : Fin d → Circle)
    (h : torusProjection v a = torusProjection v b) (q : ch29KernelOrbitQuotient v bounds) :
    ch29AmbientOnClasses v bounds a q = ch29AmbientOnClasses v bounds b q := by
  induction q using Quotient.inductionOn with
  | h z =>
    apply Quotient.sound
    refine ⟨b*a⁻¹, ?_, ?_⟩
    · have he : (b*a⁻¹)*a = b := by simp [mul_assoc]
      have hp := congrArg (torusProjection v) he
      rw [ch29TorusProjection_mul, h] at hp
      exact mul_right_cancel (hp.trans (one_mul _).symm)
    · change diagonalAction (b*a⁻¹) (diagonalAction a z.1) = diagonalAction b z.1
      rw [← ch29DiagonalAction_mul]
      simp [mul_assoc]

/-- The residual torus operates on the kernel orbit classes via a lift.
The result does not depend on the selected lift. -/
def ch29ResidualOnClasses (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hs : Function.Surjective (torusProjection v)) (a : Fin n → Circle) :
    ch29KernelOrbitQuotient v bounds → ch29KernelOrbitQuotient v bounds :=
  ch29AmbientOnClasses v bounds (hs a).choose

theorem ch29ResidualOnClasses_of_lift (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hs : Function.Surjective (torusProjection v)) (a : Fin d → Circle)
    (q : ch29KernelOrbitQuotient v bounds) :
    ch29ResidualOnClasses v bounds hs (torusProjection v a) q =
      ch29AmbientOnClasses v bounds a q :=
  ch29AmbientOnClasses_eq_of_projection_eq v bounds _ a (hs _).choose_spec q

/-- Genuine equality of moment values is exactly the residual torus orbit
relation on the literal kernel quotient. -/
theorem ch29OrbitQuotientMoment_eq_iff_residualOrbit
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v))
    (q r : ch29KernelOrbitQuotient v bounds) :
    ch29OrbitQuotientMoment v bounds hs q = ch29OrbitQuotientMoment v bounds hs r ↔
      ∃ a : Fin n → Circle, ch29ResidualOnClasses v bounds ht a q = r := by
  induction q using Quotient.inductionOn with
  | h z =>
    induction r using Quotient.inductionOn with
    | h w =>
      constructor
      · intro he
        change ch29MomentRepresentative v bounds z = ch29MomentRepresentative v bounds w at he
        have hm := congrArg (dualProjection v) he
        rw [ch29MomentRepresentative_spec, ch29MomentRepresentative_spec] at hm
        obtain ⟨a,ha⟩ := (ch29AmbientMoment_eq_iff_diagonalOrbit bounds z.1 w.1).mp hm
        refine ⟨torusProjection v a, ?_⟩
        rw [ch29ResidualOnClasses_of_lift]
        exact congrArg (Quotient.mk _) (Subtype.ext ha)
      · rintro ⟨a,ha⟩
        change ch29MomentRepresentative v bounds z = ch29MomentRepresentative v bounds w
        apply ch29DualProjection_injective v hs
        rw [ch29MomentRepresentative_spec, ch29MomentRepresentative_spec]
        change Quotient.mk _ (ch29DiagonalOnLevel v bounds (ht a).choose z) =
          Quotient.mk _ w at ha
        obtain ⟨k, -, hk⟩ := Quotient.exact ha
        change diagonalAction k (diagonalAction (ht a).choose z.1) = w.1 at hk
        rw [← hk, ch29AmbientMoment_diagonalAction, ch29AmbientMoment_diagonalAction]

/-- Identity and composition for the residual action on the orbit set. -/
theorem ch29ResidualOnClasses_laws (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (ht : Function.Surjective (torusProjection v)) :
    (∀ q, ch29ResidualOnClasses v bounds ht 1 q = q) ∧
    ∀ a b q, ch29ResidualOnClasses v bounds ht (a*b) q =
      ch29ResidualOnClasses v bounds ht a (ch29ResidualOnClasses v bounds ht b q) := by
  constructor
  · intro q
    rw [← ch29TorusProjection_one v, ch29ResidualOnClasses_of_lift]
    induction q using Quotient.inductionOn with
    | h z =>
      apply congrArg (Quotient.mk _)
      exact Subtype.ext (ch29DiagonalAction_one z.1)
  · intro a b q
    obtain ⟨A,rfl⟩ := ht a
    obtain ⟨B,rfl⟩ := ht b
    rw [← ch29TorusProjection_mul, ch29ResidualOnClasses_of_lift,
      ch29ResidualOnClasses_of_lift, ch29ResidualOnClasses_of_lift]
    induction q using Quotient.inductionOn with
    | h z =>
      apply congrArg (Quotient.mk _)
      exact Subtype.ext (ch29DiagonalAction_mul A B z.1)

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29KernelOrbitSetoid
#print axioms CannasHarness.Delzant.ch29OrbitQuotientMoment_range

#print axioms CannasHarness.Delzant.ch29OrbitQuotientMoment_eq_iff_residualOrbit

#print axioms CannasHarness.Delzant.ch29ResidualOnClasses_laws

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A new independent rank-one solver for the Gray–Moser equation

This module re-proves the genuinely needed finite-dimensional linear
solver, with smooth dependence on arbitrary parameters. It is not a
recovered copy of the lost historical ContactMoserRankOne module and
is not presented as a complete proof of Gray stability.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Smooth.Ch10GrayRankOneSolver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Covector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Pairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Covector E

/-- Precisely the contact linear-algebra hypotheses, with no chosen
Reeb vector, inverse, or complement supplied. -/
structure RegularPair (a : Covector E) (b : Pairing E) : Prop where
  nonzero : a ≠ 0
  skew : ∀ u v : E, b u v = -b v u
  kernel_nondegenerate : ∀ u : E, a u = 0 →
    (∀ v : E, a v = 0 → b u v = 0) → u = 0

/-- Add the rank-one quadratic part to the skew form. -/
def augment (a : Covector E) (b : Pairing E) : E →L[ℝ] Covector E :=
  b + a.smulRight a

@[simp] theorem augment_apply (a : Covector E) (b : Pairing E) (u v : E) :
    augment a b u v = b u v + a u * a v := rfl

theorem augment_injective {a : Covector E} {b : Pairing E} (h : RegularPair a b) :
    Function.Injective (augment a b) := by
  apply (injective_iff_map_eq_zero (augment a b)).mpr
  intro u hu
  have hself : b u u = 0 := by have hh := h.skew u u; linarith
  have he : b u u + a u * a u = 0 := by
    simpa only [augment_apply, zero_apply] using
      congrArg (fun q : Covector E => q u) hu
  have hau : a u = 0 := by nlinarith only [he, hself, sq_nonneg (a u)]
  apply h.kernel_nondegenerate u hau
  intro v hv
  have he := congrArg (fun q : Covector E => q v) hu
  simpa only [augment_apply, hau, zero_mul, add_zero, zero_apply] using he

variable [FiniteDimensional ℝ E]

/-- The rank-one augmentation is an actual continuous linear equivalence. -/
def augmentEquiv (a : Covector E) (b : Pairing E) (h : RegularPair a b) :
    E ≃L[ℝ] Covector E :=
  (LinearEquiv.ofBijective (augment a b).toLinearMap
    ⟨augment_injective h,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show Module.finrank ℝ E = Module.finrank ℝ (Covector E) from
          (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
            (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq)).mp
        (augment_injective h)⟩).toContinuousLinearEquiv

@[simp] theorem coe_augmentEquiv (a : Covector E) (b : Pairing E) (h : RegularPair a b) :
    (augmentEquiv a b h : E →L[ℝ] Covector E) = augment a b := rfl

/-- The canonical actual inverse, also defined off the regular locus. -/
def inverseAugment (a : Covector E) (b : Pairing E) : Covector E →L[ℝ] E :=
  ContinuousLinearMap.inverse (augment a b)

theorem inverseAugment_eq {a : Covector E} {b : Pairing E} (h : RegularPair a b) :
    inverseAugment a b = (augmentEquiv a b h).symm := by
  rw [inverseAugment, ← coe_augmentEquiv a b h, ContinuousLinearMap.inverse_equiv]

@[simp] theorem augment_inverseAugment {a : Covector E} {b : Pairing E}
    (h : RegularPair a b) (q : Covector E) :
    augment a b (inverseAugment a b q) = q := by
  rw [inverseAugment_eq h, ← coe_augmentEquiv a b h]
  exact (augmentEquiv a b h).apply_symm_apply q

/-- The intrinsic Reeb and horizontal Moser vectors from actual inverses. -/
def reeb (a : Covector E) (b : Pairing E) : E := inverseAugment a b a

def moser (a δ : Covector E) (b : Pairing E) : E :=
  inverseAugment a b (-δ + δ (reeb a b) • a)

/-- The original, unmodified four contact Moser equations. -/
def SolvesPair (a δ : Covector E) (b : Pairing E) (R X : E) : Prop :=
  a R = 1 ∧ (∀ v, b R v = 0) ∧ a X = 0 ∧
    ∀ v, b X v + δ v = δ R * a v

omit [FiniteDimensional ℝ E] in
/-- The original equations determine both vectors uniquely. -/
theorem solvesPair_unique {a δ : Covector E} {b : Pairing E}
    {R R' X X' : E} (h : RegularPair a b)
    (h₁ : SolvesPair a δ b R X) (h₂ : SolvesPair a δ b R' X') :
    R = R' ∧ X = X' := by
  have hR (r : E) (hr : a r = 1) (hz : ∀ v, b r v = 0) : augment a b r = a := by
    ext v
    rw [augment_apply, hr, hz v, one_mul, zero_add]
  have heR := augment_injective h
    ((hR R h₁.1 h₁.2.1).trans (hR R' h₂.1 h₂.2.1).symm)
  have hX (x r : E) (hx : a x = 0)
      (he : ∀ v, b x v + δ v = δ r * a v) :
      augment a b x = -δ + δ r • a := by
    ext v
    rw [augment_apply, hx, zero_mul, add_zero]
    change b x v = -δ v + δ r * a v
    linarith only [he v]
  refine ⟨heR, augment_injective h ?_⟩
  rw [hX X R h₁.2.2.1 h₁.2.2.2, hX X' R' h₂.2.2.1 h₂.2.2.2, heR]

theorem reeb_solves {a : Covector E} {b : Pairing E} (h : RegularPair a b) :
    a (reeb a b) = 1 ∧ ∀ v, b (reeb a b) v = 0 := by
  let R := reeb a b
  have he : augment a b R = a := augment_inverseAugment h a
  have hne : a R ≠ 0 := by
    intro hz
    have hR : R = 0 := h.kernel_nondegenerate R hz (by
      intro v hv
      have hh := congrArg (fun q : Covector E => q v) he
      simpa only [augment_apply, hz, zero_mul, add_zero, hv] using hh)
    apply h.nonzero
    rw [hR, map_zero] at he
    exact he.symm
  have hRR : b R R = 0 := by have hh := h.skew R R; linarith
  have hdiag : a R * a R = a R := by
    have hh := congrArg (fun q : Covector E => q R) he
    simpa only [augment_apply, hRR, zero_add] using hh
  have hprod : a R * (a R - 1) = 0 := by nlinarith only [hdiag]
  have haR : a R = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
  refine ⟨haR, fun v => ?_⟩
  have hh := congrArg (fun q : Covector E => q v) he
  simp only [augment_apply, haR, one_mul] at hh
  linarith only [hh]

theorem canonical_solvesPair {a δ : Covector E} {b : Pairing E} (h : RegularPair a b) :
    SolvesPair a δ b (reeb a b) (moser a δ b) := by
  obtain ⟨haR, hbR⟩ := reeb_solves h
  let R := reeb a b
  let X := moser a δ b
  have he : augment a b X = -δ + δ R • a :=
    augment_inverseAugment h (-δ + δ R • a)
  have hXR : b X R = 0 := by rw [h.skew, hbR, neg_zero]
  have haX : a X = 0 := by
    have hh := congrArg (fun q : Covector E => q R) he
    change b X R + a X * a R = -δ R + δ R * a R at hh
    rw [hXR, haR] at hh
    linarith only [hh]
  refine ⟨haR, hbR, haX, fun v => ?_⟩
  have hh := congrArg (fun q : Covector E => q v) he
  change b X v + a X * a v = -δ v + δ R * a v at hh
  rw [haX, zero_mul, add_zero] at hh
  linarith only [hh]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smoothness is proved via inversion on actual invertible continuous
linear maps. The parameter domain can be a closed time strip. -/
theorem inverseAugment_contDiffOn {s : Set P} (a : P → Covector E) (b : P → Pairing E)
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s)
    (hreg : ∀ z ∈ s, RegularPair (a z) (b z)) :
    ContDiffOn ℝ ∞ (fun z => inverseAugment (a z) (b z)) s := by
  have hA : ContDiffOn ℝ ∞ (fun z => augment (a z) (b z)) s :=
    hb.add (ha.smulRight ha)
  intro z hz
  exact (contDiffAt_map_inverse (augmentEquiv (a z) (b z) (hreg z hz))).comp_contDiffWithinAt
    z (hA z hz)

/-- Both actual pointwise solutions vary C∞ with all parameters on
exactly the original domain, with no extension hypothesis. -/
theorem smooth_canonical_pair {s : Set P}
    (a δ : P → Covector E) (b : P → Pairing E)
    (ha : ContDiffOn ℝ ∞ a s) (hδ : ContDiffOn ℝ ∞ δ s) (hb : ContDiffOn ℝ ∞ b s)
    (hreg : ∀ z ∈ s, RegularPair (a z) (b z)) :
    ContDiffOn ℝ ∞ (fun z => reeb (a z) (b z)) s ∧
    ContDiffOn ℝ ∞ (fun z => moser (a z) (δ z) (b z)) s ∧
    ∀ z ∈ s, SolvesPair (a z) (δ z) (b z) (reeb (a z) (b z)) (moser (a z) (δ z) (b z)) := by
  have hi := inverseAugment_contDiffOn a b ha hb hreg
  have hR : ContDiffOn ℝ ∞ (fun z => reeb (a z) (b z)) s := hi.clm_apply ha
  refine ⟨hR, ?_, fun z hz => canonical_solvesPair (hreg z hz)⟩
  exact hi.clm_apply (hδ.neg.add ((hδ.clm_apply hR).smul ha))

/-- A provider-shaped existence theorem, with the actual canonical
solutions and pointwise uniqueness, valid on any original parameter set. -/
theorem exists_smooth_unique_pair (s : Set P)
    (a δ : P → Covector E) (b : P → Pairing E)
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s) (hδ : ContDiffOn ℝ ∞ δ s)
    (hreg : ∀ z ∈ s, RegularPair (a z) (b z)) :
    ∃ R X : P → E, ContDiffOn ℝ ∞ R s ∧ ContDiffOn ℝ ∞ X s ∧
      (∀ z ∈ s, SolvesPair (a z) (δ z) (b z) (R z) (X z)) ∧
      ∀ z ∈ s, ∀ R' X' : E, SolvesPair (a z) (δ z) (b z) R' X' →
        R' = R z ∧ X' = X z := by
  obtain ⟨hR, hX, hS⟩ := smooth_canonical_pair a δ b ha hδ hb hreg
  refine ⟨fun z => reeb (a z) (b z), fun z => moser (a z) (δ z) (b z),
    hR, hX, hS, ?_⟩
  intro z hz R' X' h'
  exact solvesPair_unique (hreg z hz) h' (hS z hz)

end CannasHarness.Smooth.Ch10GrayRankOneSolver

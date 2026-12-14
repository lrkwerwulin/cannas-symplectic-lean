import CannasHarness.Chapter29LiteralBookAuthorDiskClutchingQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookAuthorDiskClutchingPhaseAction
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingParameters
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingFibers
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingQuotient

def bookAuthorDisjointDisksPhase (v : BookUnitPhase) : BookAuthorDisjointDisks → BookAuthorDisjointDisks :=
  Sum.map (fun q => (bookGeometricPhaseProduct v q.1,q.2)) (fun q => (bookGeometricPhaseProduct v q.1,q.2))

theorem bookAuthorDiskGlue_preservedByPhase (v : BookUnitPhase) (a b : BookAuthorDisjointDisks)
    (h : bookAuthorDiskGlue a b) :
    bookAuthorDiskGlue (bookAuthorDisjointDisksPhase v a) (bookAuthorDisjointDisksPhase v b) := by
  obtain ⟨u,p,rfl,rfl⟩ := h
  refine ⟨bookGeometricPhaseProduct v u,p,rfl,?_⟩
  change Sum.inr (bookGeometricPhaseProduct v (bookGeometricPhaseProduct u p),bookAuthorDiskBoundary true p) =
    Sum.inr (bookGeometricPhaseProduct (bookGeometricPhaseProduct v u) p,bookAuthorDiskBoundary true p)
  apply congrArg Sum.inr
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  exact (mul_assoc v.val u.val p.val).symm

def bookAuthorClutchedDiskPhase (v : BookUnitPhase) : BookAuthorClutchedDisks → BookAuthorClutchedDisks :=
  Quot.map (bookAuthorDisjointDisksPhase v) (bookAuthorDiskGlue_preservedByPhase v)

theorem bookAuthorClutchedDiskHomeomorph_phase_val (v : BookUnitPhase) (q : BookAuthorClutchedDisks) :
    (bookAuthorClutchedDiskHomeomorph (bookAuthorClutchedDiskPhase v q)).val =
      v.val • (bookAuthorClutchedDiskHomeomorph q).val := by
  refine Quot.inductionOn q ?_
  intro a
  cases a
  · exact bookAuthorDiskEval_diagonal false v _
  · exact bookAuthorDiskEval_diagonal true v _

/-- The diagram commutes for the same author-coordinate diagonal
circle and its literal period-one parametrization. -/
theorem bookAuthorClutchedDiskHomeomorph_period (t : ℝ) (q : BookAuthorClutchedDisks) :
    bookAuthorClutchedDiskHomeomorph (bookAuthorClutchedDiskPhase (bookSpherePeriodPhase t) q) =
      bookAuthorDiagonalPeriodOrbit (bookAuthorClutchedDiskHomeomorph q) t := by
  refine Quot.inductionOn q ?_
  intro a
  cases a
  · exact bookAuthorDiskEval_period false t _
  · exact bookAuthorDiskEval_period true t _

theorem bookAuthorClutchedDiskPhase_preserves_base (v : BookUnitPhase) (q : BookAuthorClutchedDisks) :
    bookAuthorClutchedDiskProjection (bookAuthorClutchedDiskPhase v q) = bookAuthorClutchedDiskProjection q := by
  refine Quot.inductionOn q ?_
  intro a
  cases a <;> rfl

theorem bookAuthorClutchedDiskPhase_zero_one (q : BookAuthorClutchedDisks) :
    bookAuthorClutchedDiskPhase (bookSpherePeriodPhase 0) q = q ∧
      bookAuthorClutchedDiskPhase (bookSpherePeriodPhase 1) q = q := by
  constructor <;> apply bookAuthorClutchedDiskHomeomorph.injective <;>
    rw [bookAuthorClutchedDiskHomeomorph_period]
  · exact (bookAuthorDiagonalPeriodOrbit_at_zero_one (bookAuthorClutchedDiskHomeomorph q)).1
  · exact (bookAuthorDiagonalPeriodOrbit_at_zero_one (bookAuthorClutchedDiskHomeomorph q)).2

theorem bookAuthorClutchedDiskPhase_mul (v u : BookUnitPhase) (q : BookAuthorClutchedDisks) :
    bookAuthorClutchedDiskPhase (bookGeometricPhaseProduct v u) q =
      bookAuthorClutchedDiskPhase v (bookAuthorClutchedDiskPhase u q) := by
  apply bookAuthorClutchedDiskHomeomorph.injective
  apply Subtype.ext
  rw [bookAuthorClutchedDiskHomeomorph_phase_val,bookAuthorClutchedDiskHomeomorph_phase_val v,
    bookAuthorClutchedDiskHomeomorph_phase_val u]
  exact (smul_smul v.val u.val (bookAuthorClutchedDiskHomeomorph q).val).symm

theorem bookAuthorClutchedDiskPhase_joint_continuous :
    Continuous (fun p : BookUnitPhase × BookAuthorClutchedDisks => bookAuthorClutchedDiskPhase p.1 p.2) := by
  let e := bookAuthorClutchedDiskHomeomorph
  let F : BookUnitPhase × BookAuthorClutchedDisks → BookAuthorIntervalLevel := fun p =>
    ⟨p.1.val • (e p.2).val,by
      rw [← bookAuthorClutchedDiskHomeomorph_phase_val p.1 p.2]
      exact (e (bookAuthorClutchedDiskPhase p.1 p.2)).property⟩
  have hv : Continuous (fun p : BookUnitPhase × BookAuthorClutchedDisks => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun p : BookUnitPhase × BookAuthorClutchedDisks => (e p.2).val) :=
    (continuous_subtype_val.comp e.continuous).comp continuous_snd
  have hF : Continuous F := (hv.smul hw).subtype_mk _
  have he (p : BookUnitPhase × BookAuthorClutchedDisks) :
      F p = e (bookAuthorClutchedDiskPhase p.1 p.2) :=
    Subtype.ext (bookAuthorClutchedDiskHomeomorph_phase_val p.1 p.2).symm
  exact (e.symm.continuous.comp hF).congr (fun p => by
    rw [Function.comp_apply,he,e.symm_apply_apply])

/-- In the actual quotient, the physical equator glues by the
clock character P(t) in the forward direction and P(-t) in reverse. -/
theorem bookAuthorClutchedDiskBoundary_clock (b : Bool) (v : BookUnitPhase) (t : ℝ) :
    bookAuthorClutchedDiskMk
        (if b then Sum.inr (v,bookAuthorDiskBoundary b (bookSpherePeriodPhase t))
         else Sum.inl (v,bookAuthorDiskBoundary b (bookSpherePeriodPhase t))) =
      bookAuthorClutchedDiskMk
        (if !b then Sum.inr
          (bookGeometricPhaseProduct v (bookSpherePeriodPhase (if b then -t else t)),
            bookAuthorDiskBoundary (!b) (bookSpherePeriodPhase t))
         else Sum.inl
          (bookGeometricPhaseProduct v (bookSpherePeriodPhase (if b then -t else t)),
            bookAuthorDiskBoundary (!b) (bookSpherePeriodPhase t))) := by
  apply (bookAuthorClutchedDiskMk_eq_iff_eval _ _).mpr
  cases b
  · exact bookAuthorDiskEval_boundary_clock false v t
  · exact bookAuthorDiskEval_boundary_clock true v t

#print axioms bookAuthorDiskGlue_preservedByPhase
#print axioms bookAuthorClutchedDiskHomeomorph_phase_val
#print axioms bookAuthorClutchedDiskHomeomorph_period
#print axioms bookAuthorClutchedDiskPhase_preserves_base
#print axioms bookAuthorClutchedDiskPhase_zero_one
#print axioms bookAuthorClutchedDiskPhase_mul
#print axioms bookAuthorClutchedDiskPhase_joint_continuous
#print axioms bookAuthorClutchedDiskBoundary_clock
end CannasHarness.Chapter29LiteralBookAuthorDiskClutchingPhaseAction

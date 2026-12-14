import CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

/-! Cannas §16.8, p.95 example: a concrete homogeneous linear zero locus.
The map [z] ↦ [0:z] is built on the literal ordinary quotient, and the
same pivot charts identify it with a closed complex coordinate plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
noncomputable section
open Set Function Filter Topology
open scoped Topology
namespace CannasHarness.Ch16ProjectiveHyperplane

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas

variable {d : ℕ}
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel

/-- Prepending a zero, both on nonzero homogeneous representatives
and on the literal affine chart models. -/
def coordinateZeroInsert (d : ℕ) : V d →L[ℂ] V (d+1) where
  toFun z := Fin.cases 0 z
  map_add' z w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : ℂ) = 0 + 0
      simp
    · rfl
  map_smul' c z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : ℂ) = c * 0
      simp
    · rfl
  cont := by
    apply continuous_pi
    intro i
    exact Fin.cases (continuous_const : Continuous (fun _ : V d => (0 : ℂ)))
      (fun j => continuous_apply j) i

@[simp] theorem coordinateZeroInsert_zero (z : V d) : coordinateZeroInsert d z 0 = 0 := rfl
@[simp] theorem coordinateZeroInsert_succ (z : V d) (j : Fin d) :
    coordinateZeroInsert d z j.succ = z j := rfl

def coordinateDropFirst (d : ℕ) : V (d+1) →L[ℂ] V d where
  toFun z j := z j.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi (fun j => continuous_apply j.succ)

@[simp] theorem coordinateDropFirst_apply (z : V (d+1)) (j : Fin d) :
    coordinateDropFirst d z j = z j.succ := rfl

@[simp] theorem coordinateDropFirst_zeroInsert (z : V d) :
    coordinateDropFirst d (coordinateZeroInsert d z) = z := rfl

theorem coordinateZeroInsert_injective (d : ℕ) : Injective (coordinateZeroInsert d) :=
  (show LeftInverse (coordinateDropFirst d) (coordinateZeroInsert d) from
    coordinateDropFirst_zeroInsert).injective

theorem coordinateZeroInsert_range (d : ℕ) :
    range (coordinateZeroInsert d) = {z : V (d+1) | z 0 = 0} := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    rfl
  · intro hz
    refine ⟨coordinateDropFirst d z,?_⟩
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hz.symm
    · rfl

def nonzeroZeroInsert (z : NonzeroVector (d+1)) : NonzeroVector (d+1+1) :=
  ⟨coordinateZeroInsert (d+1) z.val, fun h => z.property
    (coordinateZeroInsert_injective (d+1) (h.trans (map_zero (coordinateZeroInsert (d+1))).symm))⟩

private theorem projective_mk_eq_iff {m : ℕ} (z w : NonzeroVector m) :
    complexQuotientMk (ordinaryWeights m) z = complexQuotientMk (ordinaryWeights m) w ↔
      ∃ c : ℂˣ, ∀ j, c.val * w.val j = z.val j := by
  letI := complexNonzeroAction (ordinaryWeights m)
  constructor
  · intro h
    have hr : MulAction.orbitRel ℂˣ (NonzeroVector m) z w := Quotient.exact h
    obtain ⟨c,hc⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
    refine ⟨c,fun j => ?_⟩
    have he := congrFun (congrArg Subtype.val hc) j
    change c.val ^ 1 * w.val j = z.val j at he
    simpa only [pow_one] using he
  · rintro ⟨c,hc⟩
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨c,Subtype.ext (funext (fun j => ?_))⟩
    change c.val ^ 1 * w.val j = z.val j
    simpa only [pow_one] using hc j

private theorem projective_zeroInsert_respects (z w : NonzeroVector (d+1))
    (h : letI := complexNonzeroAction (ordinaryWeights (d+1))
         MulAction.orbitRel ℂˣ (NonzeroVector (d+1)) z w) :
    complexQuotientMk (ordinaryWeights (d+1+1)) (nonzeroZeroInsert z) =
      complexQuotientMk (ordinaryWeights (d+1+1)) (nonzeroZeroInsert w) := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  obtain ⟨c,hc⟩ := (projective_mk_eq_iff z w).mp (Quotient.sound h)
  refine (projective_mk_eq_iff _ _).mpr ⟨c,fun j => ?_⟩
  change c.val * coordinateZeroInsert (d+1) w.val j =
    coordinateZeroInsert (d+1) z.val j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · exact hc k

/-- The homogeneous linear embedding descends through actual complex-unit orbits. -/
def actualProjectiveCoordinateHyperplane (d : ℕ) : Q d → Q (d+1) := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  exact Quotient.lift (fun z =>
    complexQuotientMk (ordinaryWeights (d+1+1)) (nonzeroZeroInsert z))
    projective_zeroInsert_respects

theorem actualProjectiveCoordinateHyperplane_mk (z : NonzeroVector (d+1)) :
    actualProjectiveCoordinateHyperplane d (complexQuotientMk (ordinaryWeights (d+1)) z) =
      complexQuotientMk (ordinaryWeights (d+1+1)) (nonzeroZeroInsert z) := rfl

theorem actualProjectiveCoordinateHyperplane_continuous (d : ℕ) :
    Continuous (actualProjectiveCoordinateHyperplane d) := by
  have ci : Continuous (nonzeroZeroInsert (d := d)) :=
    ((coordinateZeroInsert (d+1)).continuous.comp continuous_subtype_val).subtype_mk _
  exact ((show Continuous (complexQuotientMk (ordinaryWeights (d+1+1))) from continuous_quot_mk).comp
    ci).quotient_lift projective_zeroInsert_respects

theorem actualProjectiveCoordinateHyperplane_injective (d : ℕ) :
    Injective (actualProjectiveCoordinateHyperplane d) := by
  intro p q
  refine Quotient.inductionOn p (fun z => Quotient.inductionOn q (fun w h => ?_))
  obtain ⟨c,hc⟩ := (projective_mk_eq_iff (nonzeroZeroInsert z) (nonzeroZeroInsert w)).mp h
  exact (projective_mk_eq_iff z w).mpr ⟨c,fun j => hc j.succ⟩

theorem actualProjectiveCoordinateHyperplane_source_iff (i : Fin (d+1)) (q : Q d) :
    actualProjectiveCoordinateHyperplane d q ∈ (ordinaryStdChart i.succ).source ↔
      q ∈ (ordinaryStdChart i).source := by
  refine Quotient.inductionOn q (fun z => ?_)
  rw [show (Quotient.mk _ z : Q d) = complexQuotientMk (ordinaryWeights (d+1)) z from rfl,
    actualProjectiveCoordinateHyperplane_mk, ordinaryStdChart_source, ordinaryStdChart_source,
    mem_coordinatePatch_mk_iff, mem_coordinatePatch_mk_iff]
  rfl

/-- The image is the zero locus of the literal leading homogeneous coordinate. -/
theorem actualProjectiveCoordinateHyperplane_range (d : ℕ) :
    range (actualProjectiveCoordinateHyperplane d) =
      (ordinaryStdChart (0 : Fin (d+1+1))).sourceᶜ := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    refine Quotient.inductionOn p (fun z => ?_)
    change ¬ actualProjectiveCoordinateHyperplane d
      (complexQuotientMk (ordinaryWeights (d+1)) z) ∈ (ordinaryStdChart (0 : Fin (d+1+1))).source
    rw [actualProjectiveCoordinateHyperplane_mk, ordinaryStdChart_source, mem_coordinatePatch_mk_iff]
    exact fun hn => hn rfl
  · refine Quotient.inductionOn q (fun z hz => ?_)
    change ¬ complexQuotientMk (ordinaryWeights (d+1+1)) z ∈
      (ordinaryStdChart (0 : Fin (d+1+1))).source at hz
    rw [ordinaryStdChart_source, mem_coordinatePatch_mk_iff] at hz
    have h0 : z.val 0 = 0 := not_ne_iff.mp hz
    have htail : coordinateDropFirst (d+1) z.val ≠ 0 := by
      intro he
      apply z.property
      funext j
      refine Fin.cases h0 (fun k => congrFun he k) j
    let u : NonzeroVector (d+1) := ⟨coordinateDropFirst (d+1) z.val,htail⟩
    refine ⟨complexQuotientMk (ordinaryWeights (d+1)) u,?_⟩
    rw [actualProjectiveCoordinateHyperplane_mk]
    apply congrArg (complexQuotientMk (ordinaryWeights (d+1+1)))
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact h0.symm
    · rfl

theorem actualProjectiveCoordinateHyperplane_isClosed_range (d : ℕ) :
    IsClosed (range (actualProjectiveCoordinateHyperplane d)) := by
  rw [actualProjectiveCoordinateHyperplane_range]
  exact (ordinaryStdChart (0 : Fin (d+1+1))).open_source.isClosed_compl

/-- Actual native cross-dimensional chart equality, not a separate projective model. -/
theorem actualProjectiveCoordinateHyperplane_chart (i : Fin (d+1)) (q : Q d)
    (hq : q ∈ (ordinaryStdChart i).source) :
    ordinaryStdChart i.succ (actualProjectiveCoordinateHyperplane d q) =
      coordinateZeroInsert d (ordinaryStdChart i q) := by
  revert hq
  refine Quotient.inductionOn q (fun z hq => ?_)
  change (complexQuotientMk (ordinaryWeights (d+1)) z) ∈ (ordinaryStdChart i).source at hq
  rw [ordinaryStdChart_source, mem_coordinatePatch_mk_iff] at hq
  change ordinaryStdChart i.succ (actualProjectiveCoordinateHyperplane d
    (complexQuotientMk (ordinaryWeights (d+1)) z)) = _
  rw [actualProjectiveCoordinateHyperplane_mk]
  funext k
  rw [ordinaryStdChart_mk i.succ (nonzeroZeroInsert z) hq]
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [Fin.succ_succAbove_zero]
    change (0 : ℂ) / z.val i = 0
    exact zero_div _
  · rw [Fin.succ_succAbove_succ, coordinateZeroInsert_succ]
    change z.val (i.succAbove j) / z.val i =
      ordinaryStdChart i (complexQuotientMk (ordinaryWeights (d+1)) z) j
    exact (ordinaryStdChart_mk i z hq j).symm

theorem actualProjectiveCoordinateHyperplane_chartInverse (i : Fin (d+1)) :
    actualProjectiveCoordinateHyperplane d ∘ ((ordinaryStdChart i).symm : V d → Q d) =
      ((ordinaryStdChart i.succ).symm : V (d+1) → Q (d+1)) ∘ coordinateZeroInsert d := by
  funext z
  let q := (ordinaryStdChart i).symm z
  have hz : z ∈ (ordinaryStdChart i).target := by rw [ordinaryStdChart_target]; exact mem_univ _
  have hq : q ∈ (ordinaryStdChart i).source := (ordinaryStdChart i).map_target hz
  have he := (actualProjectiveCoordinateHyperplane_source_iff i q).mpr hq
  have H := actualProjectiveCoordinateHyperplane_chart i q hq
  change actualProjectiveCoordinateHyperplane d q = (ordinaryStdChart i.succ).symm
    (coordinateZeroInsert d z)
  rw [← (ordinaryStdChart i).right_inv hz, ← H, (ordinaryStdChart i.succ).left_inv he]

#print axioms coordinateZeroInsert_range
#print axioms actualProjectiveCoordinateHyperplane
#print axioms actualProjectiveCoordinateHyperplane_injective
#print axioms actualProjectiveCoordinateHyperplane_continuous
#print axioms actualProjectiveCoordinateHyperplane_source_iff
#print axioms actualProjectiveCoordinateHyperplane_range
#print axioms actualProjectiveCoordinateHyperplane_isClosed_range
#print axioms actualProjectiveCoordinateHyperplane_chart
#print axioms actualProjectiveCoordinateHyperplane_chartInverse
end CannasHarness.Ch16ProjectiveHyperplane

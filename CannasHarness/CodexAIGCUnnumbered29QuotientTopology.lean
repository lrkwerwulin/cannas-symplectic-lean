import CannasHarness.CodexAIGCUnnumbered29QuotientMoment

/-!
# Quotient topology of the actual Delzant vertex phase patch

The kernel orbit projection is open, and the complementary-nonzero
phase patch is open and saturated in the genuine zero level.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set Topology

variable {n d : ℕ}

/-- A fixed ambient torus multiplier acts continuously on the genuine level. -/
theorem ch29DiagonalOnLevel_continuous (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (a : Fin d → Circle) : Continuous (ch29DiagonalOnLevel v bounds a) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun z : zeroLevel v bounds ↦ (a i : ℂ) * z.1 i)
  exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

local notation "q₀" => Quotient.mk (ch29KernelOrbitSetoid _ _)

/-- The literal kernel-torus quotient projection is open. The preimage of
the image of an open level set is the union of its open kernel translates. -/
theorem ch29KernelOrbitQuotient_isOpenMap (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    IsOpenMap (Quotient.mk (ch29KernelOrbitSetoid v bounds)) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have he : q₀ ⁻¹' (q₀ '' U) =
      ⋃ a : {a : Fin d → Circle // torusProjection v a = 1},
        ch29DiagonalOnLevel v bounds a.1 ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨y, hyU, hyz⟩
      obtain ⟨a, ha, he⟩ := Quotient.exact hyz.symm
      have hp : ch29DiagonalOnLevel v bounds a z = y := Subtype.ext he
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩,
        show ch29DiagonalOnLevel v bounds a z ∈ U from hp.symm ▸ hyU⟩
    · intro hz
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz
      refine ⟨ch29DiagonalOnLevel v bounds a.1 z, ha, ?_⟩
      have hp : (ch29KernelOrbitSetoid v bounds).r z
          (ch29DiagonalOnLevel v bounds a.1 z) := ⟨a.1, a.2, rfl⟩
      exact (Quotient.sound hp).symm
  change IsOpen (q₀ ⁻¹' (q₀ '' U))
  rw [he]
  exact isOpen_iUnion (fun a ↦ hU.preimage (ch29DiagonalOnLevel_continuous v bounds a.1))

/-- Restrict to any saturated open level patch. The inherited topology on
its image is the quotient topology of the restricted orbit projection. -/
theorem ch29KernelOrbitQuotient_restrict_open (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (U : Set (zeroLevel v bounds)) (hU : IsOpen U)
    (hinv : ∀ z w : zeroLevel v bounds, (ch29KernelOrbitSetoid v bounds).r z w → z ∈ U → w ∈ U) :
    let q := Quotient.mk (ch29KernelOrbitSetoid v bounds)
    q ⁻¹' (q '' U) = U ∧ IsOpen (q '' U) ∧
      IsQuotientMap ((q '' U).restrictPreimage q) := by
  let q := Quotient.mk (ch29KernelOrbitSetoid v bounds)
  have he : q ⁻¹' (q '' U) = U := by
    ext z
    constructor
    · rintro ⟨y,hy,he⟩
      exact hinv y z (Quotient.exact he) hy
    · intro hz
      exact ⟨z,hz,rfl⟩
  have hO := ch29KernelOrbitQuotient_isOpenMap v bounds U hU
  exact ⟨he, hO, isQuotientMap_quotient_mk'.restrictPreimage_isOpen hO⟩

/-- The actual vertex phase patch in the zero level, before taking orbits. -/
def ch29NonzeroPhasePatch (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) : Set (zeroLevel v bounds) :=
  {z | ∀ j ∉ Set.range face, z.1 j ≠ 0}

/-- Nonvanishing of all complementary coordinates cuts out an open patch. -/
theorem ch29NonzeroPhasePatch_isOpen (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) : IsOpen (ch29NonzeroPhasePatch v bounds face) := by
  classical
  rw [show ch29NonzeroPhasePatch v bounds face =
      ⋂ j : {j : Fin d // j ∉ Set.range face}, {z : zeroLevel v bounds | z.1 j ≠ 0} by
    ext z
    simp [ch29NonzeroPhasePatch]]
  exact isOpen_iInter_of_finite (fun j ↦
    isOpen_ne_fun ((continuous_apply j.1).comp continuous_subtype_val) continuous_const)

/-- The open phase patch is saturated, since unit-modulus factors do not
alter which coordinates vanish. -/
theorem ch29NonzeroPhasePatch_saturated (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d)
    (z w : zeroLevel v bounds) (he : (ch29KernelOrbitSetoid v bounds).r z w)
    (hz : z ∈ ch29NonzeroPhasePatch v bounds face) :
    w ∈ ch29NonzeroPhasePatch v bounds face := by
  obtain ⟨a, _, ha⟩ := he
  intro j hj
  rw [← congrFun ha j]
  change (a j : ℂ) * z.1 j ≠ 0
  apply mul_ne_zero _ (hz j hj)
  intro e
  have h := Circle.norm_coe (a j)
  rw [e, norm_zero] at h
  exact zero_ne_one h

/-- The complement-nonzero phase patch descends to an open subspace, with
the correct restricted quotient topology. -/
theorem ch29NonzeroPhasePatch_quotientTopology (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) :
    let q := Quotient.mk (ch29KernelOrbitSetoid v bounds)
    let U := ch29NonzeroPhasePatch v bounds face
    q ⁻¹' (q '' U) = U ∧ IsOpen (q '' U) ∧
      IsQuotientMap ((q '' U).restrictPreimage q) :=
  ch29KernelOrbitQuotient_restrict_open v bounds _ (ch29NonzeroPhasePatch_isOpen v bounds face)
    (ch29NonzeroPhasePatch_saturated v bounds face)

#print axioms ch29KernelOrbitQuotient_isOpenMap
#print axioms ch29KernelOrbitQuotient_restrict_open
#print axioms ch29NonzeroPhasePatch_quotientTopology

end CannasHarness.Delzant

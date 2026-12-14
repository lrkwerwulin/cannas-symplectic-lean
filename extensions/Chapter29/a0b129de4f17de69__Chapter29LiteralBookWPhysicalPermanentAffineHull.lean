import CannasHarness.Chapter29LiteralBookWPhysicalPrincipalSupport
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalPermanentAffineHull
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalPrincipalSupport

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "E" => (K → ℝ)
local notation "V" => (E →L[ℝ] ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "U" => bookWPhysicalUniversalActive normal bound rows

def bookWPhysicalPermanentAffineEquations : Set V :=
  {q | ∀ i ∈ U, q (n i) = bound i.val}

local notation "B" => bookWPhysicalPermanentAffineEquations normal bound rows

def bookWPhysicalPermanentTangent : Submodule ℝ V :=
  ⨅ i : U, (ContinuousLinearMap.apply ℝ ℝ (n i.val)).toLinearMap.ker

local notation "D₀" => bookWPhysicalPermanentTangent normal bound rows

theorem bookWPhysicalPermanentTangent_mem_iff (v : V) :
    v ∈ D₀ ↔ ∀ i ∈ U, v (n i) = 0 := by
  rw [bookWPhysicalPermanentTangent,Submodule.mem_iInf]
  change (∀ i : U, v (n i.val) = 0) ↔ _
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.property⟩

omit [Fintype K] in
theorem bookWPhysicalHalfspace_subset_permanentEquations : P ⊆ B := by
  intro q hq i hi
  exact hi (⟨q,hq⟩ : P)

theorem bookWPhysicalPermanentAffineEquations_eq_mk (q : P) :
    B = (AffineSubspace.mk' q.val D₀ : Set V) := by
  ext a
  change a ∈ B ↔ a ∈ AffineSubspace.mk' q.val D₀
  rw [AffineSubspace.mem_mk',bookWPhysicalPermanentTangent_mem_iff]
  have hq := bookWPhysicalHalfspace_subset_permanentEquations normal bound rows q.property
  change (∀ i ∈ U, a (n i) = bound i.val) ↔ (∀ i ∈ U, a (n i) - q.val (n i) = 0)
  constructor
  · intro h i hi
    exact sub_eq_zero.mpr ((h i hi).trans (hq i hi).symm)
  · intro h i hi
    exact (sub_eq_zero.mp (h i hi)).trans (hq i hi)

private def strictRemaining : Set V :=
  ⋂ i : {j : D // j ∉ U}, {q : V | q (n i.val) < bound i.val.val}

local notation "S" => strictRemaining normal bound rows

private theorem strictRemaining_open : IsOpen S := by
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (ContinuousLinearMap.apply ℝ ℝ (n i.val)).continuous continuous_const

omit [Fintype K] in
private theorem strictRemaining_mem_iff (q : P) : q.val ∈ S ↔ A q = U := by
  rw [strictRemaining,mem_iInter]
  constructor
  · intro h
    apply Subset.antisymm _ (bookWPhysicalUniversalActive_subset normal bound rows q)
    intro i hi
    by_contra hu
    exact (h ⟨i,hu⟩).ne hi
  · intro h i
    apply lt_of_le_of_ne (q.property i.val)
    intro he
    have hu : i.val ∈ A q := he
    exact i.property (h.le hu)

omit [Fintype K] in
private theorem mem_halfspace_of_permanent_strict {q : V} (hq : q ∈ B) (hs : q ∈ S) : q ∈ P := by
  intro i
  by_cases hi : i ∈ U
  · exact (hq i hi).le
  · exact ((mem_iInter.mp hs) ⟨i,hi⟩).le

private theorem add_smul_mem_permanent {q v : V} (hq : q ∈ B) (hv : v ∈ D₀) (t : ℝ) :
    q + t • v ∈ B := by
  intro i hi
  change q (n i) + t * v (n i) = bound i.val
  rw [hq i hi,(bookWPhysicalPermanentTangent_mem_iff normal bound rows v).mp hv i hi,mul_zero,add_zero]

private theorem positive_time_mem {I : Set ℝ} (hI : IsOpen I) (h₀ : 0 ∈ I) :
    ∃ t : ℝ, 0 < t ∧ t ∈ I := by
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hI 0 h₀
  refine ⟨ε/2,by positivity,hB ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < ε/2)]
  linarith

/-- Near a minimum-label point the original feasible set contains
a genuine two-sided small line in each direction preserving the
permanently tight equations. The radius can depend on the direction. -/
theorem bookWPhysicalPrincipal_twoSided_feasible (q : P) (hq : A q = U) (v : V) (hv : v ∈ D₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → q.val + t • v ∈ P := by
  let g : ℝ → V := fun t => q.val + t • v
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hO : IsOpen (g ⁻¹' S) := (strictRemaining_open normal bound rows).preimage hg
  have h₀ : 0 ∈ g ⁻¹' S := by
    change q.val + (0 : ℝ) • v ∈ S
    rwa [zero_smul,add_zero,strictRemaining_mem_iff]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO 0 h₀
  refine ⟨ε,hε,fun t ht => mem_halfspace_of_permanent_strict normal bound rows ?_ (hball ?_)⟩
  · exact add_smul_mem_permanent normal bound rows
      (bookWPhysicalHalfspace_subset_permanentEquations normal bound rows q.property) hv t
  · simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht

/-- The affine hull of the original physical body is computed,
rather than supplied. All its directions and only those directions
annihilate the original permanently active rows. -/
theorem bookWPhysical_affineSpan_direction_eq_permanentTangent (hP : (P).Nonempty) :
    (affineSpan ℝ P).direction = D₀ := by
  obtain ⟨q,hq⟩ := bookWPhysical_exists_principalActiveValue normal bound rows hP
  have hsubset : P ⊆ (AffineSubspace.mk' q.val D₀ : Set V) := by
    rw [← bookWPhysicalPermanentAffineEquations_eq_mk normal bound rows q]
    exact bookWPhysicalHalfspace_subset_permanentEquations normal bound rows
  apply le_antisymm
  · have hh := AffineSubspace.direction_le (affineSpan_le_of_subset_coe hsubset)
    simpa only [AffineSubspace.direction_mk'] using hh
  · intro v hv
    obtain ⟨ε,hε,hB⟩ := bookWPhysicalPrincipal_twoSided_feasible normal bound rows q hq v hv
    let t := ε / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have hmem : q.val + t • v ∈ P := hB t (by rw [abs_of_pos ht]; dsimp [t]; linarith)
    have hh := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ P hmem) (subset_affineSpan ℝ P q.property)
    change (q.val + t • v) - q.val ∈ (affineSpan ℝ P).direction at hh
    rw [add_sub_cancel_left] at hh
    have hr := (affineSpan ℝ P).direction.smul_mem t⁻¹ hh
    rwa [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at hr

theorem bookWPhysical_affineSpan_eq_permanentEquations (hP : (P).Nonempty) :
    (affineSpan ℝ P : Set V) = B := by
  have hD := bookWPhysical_affineSpan_direction_eq_permanentTangent normal bound rows hP
  obtain ⟨q,hq⟩ := hP
  have hmem := subset_affineSpan ℝ P hq
  rw [← AffineSubspace.mk'_eq hmem,hD]
  exact (bookWPhysicalPermanentAffineEquations_eq_mk normal bound rows ⟨q,hq⟩).symm

/-- Exact principal support is the relative interior in this actual
affine hull, in its inherited topology. The reverse implication uses
a slack witness to continue a line past the proposed interior point. -/
theorem bookWPhysicalPrincipal_relativeInterior_iff (q : P) :
    (⟨q.val,bookWPhysicalHalfspace_subset_permanentEquations normal bound rows q.property⟩ : B) ∈
      interior ((Subtype.val : B → V) ⁻¹' P) ↔ A q = U := by
  constructor
  · intro h
    apply Subset.antisymm _ (bookWPhysicalUniversalActive_subset normal bound rows q)
    intro i hi
    by_contra hu
    obtain ⟨r,hr⟩ := not_forall.mp (show ¬ ∀ r : P, i ∈ A r from hu)
    let v : V := q.val - r.val
    have hv : v ∈ D₀ := (bookWPhysicalPermanentTangent_mem_iff normal bound rows v).mpr fun j hj =>
      sub_eq_zero.mpr ((hj q).trans (hj r).symm)
    let g : ℝ → B := fun t => ⟨q.val+t • v,add_smul_mem_permanent normal bound rows
      (bookWPhysicalHalfspace_subset_permanentEquations normal bound rows q.property) hv t⟩
    have hg : Continuous g := (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
    have h₀ : 0 ∈ g ⁻¹' interior ((Subtype.val : B → V) ⁻¹' P) := by
      have he : g 0 = (⟨q.val,bookWPhysicalHalfspace_subset_permanentEquations normal bound rows q.property⟩ : B) := by
        apply Subtype.ext
        change q.val + (0 : ℝ) • v = q.val
        simp
      change g 0 ∈ interior ((Subtype.val : B → V) ⁻¹' P)
      rwa [he]
    obtain ⟨t,ht,hgₜ⟩ := positive_time_mem (isOpen_interior.preimage hg) h₀
    have hm : g t ∈ interior ((Subtype.val : B → V) ⁻¹' P) := hgₜ
    have hF : g t ∈ (Subtype.val : B → V) ⁻¹' P := interior_subset hm
    have hB := (show (g t).val ∈ P from hF) i
    change q.val (n i) + t * (q.val (n i)-r.val (n i)) ≤ bound i.val at hB
    have hl : r.val (n i) < bound i.val := lt_of_le_of_ne (r.property i) hr
    change q.val (n i) = bound i.val at hi
    rw [hi] at hB
    linarith [mul_pos ht (sub_pos.mpr hl)]
  · intro h
    have hsub : (Subtype.val : B → V) ⁻¹' S ⊆ (Subtype.val : B → V) ⁻¹' P := by
      intro y hy
      exact mem_halfspace_of_permanent_strict normal bound rows y.property hy
    exact interior_maximal hsub
      ((strictRemaining_open normal bound rows).preimage continuous_subtype_val)
      ((strictRemaining_mem_iff normal bound rows q).mpr h)

/-- A nonempty physical body has nonempty *ambient* interior
exactly when all its permanently tight normals vanish. This
allows true redundant zero rows. -/
theorem bookWPhysical_interior_nonempty_iff_universalNormals_zero (hP : (P).Nonempty) :
    (interior P).Nonempty ↔ ∀ i ∈ U, n i = 0 := by
  constructor
  · rintro ⟨q,hq⟩ i hi
    by_contra hn
    obtain ⟨k,hk⟩ := not_forall.mp (show ¬ ∀ k : K, n i k = 0 from fun he => hn (funext he))
    let v : V := ContinuousLinearMap.proj k
    let g : ℝ → V := fun t => q + t • v
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have h₀ : 0 ∈ g ⁻¹' interior P := by
      change q + (0 : ℝ) • v ∈ interior P
      rwa [zero_smul,add_zero]
    obtain ⟨t,ht,hm⟩ := positive_time_mem (isOpen_interior.preimage hg) h₀
    have hF : g t ∈ P := interior_subset hm
    have e₀ : q (n i) = bound i.val := hi ⟨q,interior_subset hq⟩
    have e₁ : q (n i) + t * n i k = bound i.val := hi ⟨g t,hF⟩
    rw [e₀] at e₁
    have hz : t * n i k = 0 := by linarith
    exact (mul_ne_zero ht.ne' hk) hz
  · intro h
    obtain ⟨q,hq⟩ := bookWPhysical_exists_principalActiveValue normal bound rows hP
    have hB : B = Set.univ := by
      apply Set.eq_univ_of_forall
      intro r i hi
      have he : q.val (n i) = bound i.val := hi q
      rw [h i hi,map_zero] at he
      rw [h i hi,map_zero,he]
    have hs : S ⊆ P := by
      intro r hr
      apply mem_halfspace_of_permanent_strict normal bound rows _ hr
      rw [hB]
      exact mem_univ _
    exact ⟨q.val,interior_maximal hs (strictRemaining_open normal bound rows)
      ((strictRemaining_mem_iff normal bound rows q).mpr hq)⟩

#print axioms bookWPhysicalPermanentTangent_mem_iff
#print axioms bookWPhysicalHalfspace_subset_permanentEquations
#print axioms bookWPhysicalPermanentAffineEquations_eq_mk
#print axioms bookWPhysicalPrincipal_twoSided_feasible
#print axioms bookWPhysical_affineSpan_direction_eq_permanentTangent
#print axioms bookWPhysical_affineSpan_eq_permanentEquations
#print axioms bookWPhysicalPrincipal_relativeInterior_iff
#print axioms bookWPhysical_interior_nonempty_iff_universalNormals_zero
end CannasHarness.Chapter29LiteralBookWPhysicalPermanentAffineHull

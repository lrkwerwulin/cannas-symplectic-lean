import CannasHarness.Chapter29LiteralBookWPhysicalPermanentAffineHull
import CannasHarness.Chapter29LiteralBookWPhysicalAffineFaceReflection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalResidualKernel
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalStabilizerPeriodReflection
open CannasHarness.Chapter29LiteralBookWPhysicalStabilizerNormalReflection
open CannasHarness.Chapter29LiteralBookWPhysicalAffineFaceReflection
open CannasHarness.Chapter29LiteralBookWPhysicalPrincipalSupport
open CannasHarness.Chapter29LiteralBookWPhysicalPermanentAffineHull

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "E" => (K → ℝ)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "U" => bookWPhysicalUniversalActive normal bound rows
local notation "H" => bookWPhysicalResidualStabilizer normal bound rows
local notation "R" => bookWPhysicalResidualRotation normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "W" => literalBookActiveRealSpace normal bound rows
local notation "C" => Submodule.span ℝ (n '' U)
local notation "per" => literalBookStockPeriod K

/-- Whole kernel of the literal residual action, not the kernel
of a substitute homomorphism or the identity component. -/
def bookWPhysicalGlobalResidualKernel (hβ : Surjective β) : AddSubgroup T :=
  ⨅ x : Q, H hβ x

local notation "N" => bookWPhysicalGlobalResidualKernel normal bound rows

omit [Fintype K] in
theorem bookWPhysicalGlobalResidualKernel_mem_iff (hβ : Surjective β) (a : T) :
    a ∈ N hβ ↔ ∀ x : Q, R hβ a x = x := by
  rw [bookWPhysicalGlobalResidualKernel,AddSubgroup.mem_iInf]
  exact forall_congr' fun x => bookWPhysicalResidualStabilizer_mem normal bound rows hβ x a

theorem bookWPhysicalGlobalResidualKernel_eq_top_of_empty (hβ : Surjective β) (hP : ¬(P).Nonempty) :
    N hβ = ⊤ := by
  apply top_unique
  intro a _
  apply (bookWPhysicalGlobalResidualKernel_mem_iff normal bound rows hβ a).mpr
  intro x
  exact (hP ⟨(p hβ x).val,(p hβ x).property⟩).elim

theorem bookWPhysicalGlobalResidualKernel_eq_stabilizer_of_principal (hβ : Surjective β) (x : Q)
    (hx : A (p hβ x) = U) : N hβ = H hβ x := by
  apply le_antisymm (iInf_le _ x)
  apply le_iInf
  intro y
  apply (bookWPhysicalFullStabilizer_le_iff_activeNormalSpan normal bound rows hβ x y).mpr
  rw [hx]
  exact Submodule.span_mono (image_mono (bookWPhysicalUniversalActive_subset normal bound rows (p hβ y)))

/-- The actual kernel equals the period image of the real span of the
signed physical normals tight on the entire genuine nonempty body. -/
theorem bookWPhysicalGlobalResidualKernel_eq_periodUniversalSpan (hβ : Surjective β) (hP : (P).Nonempty) :
    (N hβ : Set T) = per '' (C : Set E) := by
  obtain ⟨x,hx⟩ := bookWPhysical_exists_principalOrbitPoint normal bound rows hβ hP
  rw [bookWPhysicalGlobalResidualKernel_eq_stabilizer_of_principal normal bound rows hβ x hx,
    bookWPhysicalFullStabilizer_eq_periodActiveSpace]
  have hW : W (μ hβ x) = C := by
    have h := bookWPhysicalActiveRealSpace_eq_span normal bound rows (p hβ x)
    rwa [hx] at h
  rw [hW]

/-- Exactly this true principal part has no stabilizer larger than the
global kernel. No independence, compactness, or chosen integral mark. -/
theorem bookWPhysicalStabilizer_eq_globalKernel_iff_principalSupport (hβ : Surjective β) (hP : (P).Nonempty)
    (x : Q) : H hβ x = N hβ ↔ x ∈ Y hβ U := by
  obtain ⟨y,hy⟩ := bookWPhysical_exists_principalOrbitPoint normal bound rows hβ hP
  rw [bookWPhysicalGlobalResidualKernel_eq_stabilizer_of_principal normal bound rows hβ y hy]
  have hs : A (p hβ y) ⊆ A (p hβ x) := by
    rw [hy]
    exact bookWPhysicalUniversalActive_subset normal bound rows (p hβ x)
  have hh := bookWPhysicalFullStabilizer_eq_iff_actualActiveEq_at_commonFace normal bound rows hβ
    x y (p hβ x) Subset.rfl hs
  rw [hy] at hh
  exact hh

private theorem half_period_ne_zero : ((1/2 : ℝ) : BookAddCircle) ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_of_pos_iff (1 : ℝ)
    zero_lt_one (by norm_num : (0:ℝ) < 1/2)).mp h
  have he : (m : ℝ) = 1/2 := by simpa [nsmul_eq_mul] using hm
  have hlt : m < 1 := by
    exact_mod_cast (show (m : ℝ) < 1 by linarith)
  have hz : m = 0 := Nat.lt_one_iff.mp hlt
  rw [hz] at he
  norm_num at he

omit [Fintype K] in
private theorem zero_of_all_periods_zero (v : E) (h : ∀ t : ℝ, per (t • v) = 0) : v = 0 := by
  funext k
  change v k = 0
  by_contra hk
  have he : ((1/2 : ℝ)/v k) * v k = 1/2 := div_mul_cancel₀ _ hk
  have ht := congrFun (h ((1/2 : ℝ)/v k)) k
  change ((((1/2 : ℝ)/v k) * v k : ℝ) : BookAddCircle) = 0 at ht
  rw [he] at ht
  exact half_period_ne_zero ht

theorem bookWPhysicalGlobalResidualKernel_eq_bot_iff_universalNormals_zero
    (hβ : Surjective β) (hP : (P).Nonempty) : N hβ = ⊥ ↔ ∀ i ∈ U, n i = 0 := by
  have he := bookWPhysicalGlobalResidualKernel_eq_periodUniversalSpan normal bound rows hβ hP
  constructor
  · intro h i hi
    apply zero_of_all_periods_zero
    intro t
    have hv : n i ∈ C := Submodule.subset_span ⟨i,hi,rfl⟩
    have hm : per (t • n i) ∈ (N hβ : Set T) := by
      rw [he]
      exact ⟨_,(C).smul_mem t hv,rfl⟩
    rw [h] at hm
    exact AddSubgroup.mem_bot.mp hm
  · intro h
    apply bot_unique
    intro a ha
    change a ∈ (N hβ : Set T) at ha
    rw [he] at ha
    obtain ⟨v,hv,rfl⟩ := ha
    have hC : C ≤ ⊥ := Submodule.span_le.mpr (by
      rintro _ ⟨i,hi,rfl⟩
      rw [h i hi]
      exact Submodule.zero_mem _)
    have hz := (Submodule.mem_bot ℝ).mp (hC hv)
    simpa only [hz,map_zero] using (AddSubgroup.zero_mem (⊥ : AddSubgroup T))

/-- For the same literal author-w quotient over a nonempty input:
ambient full dimensionality is precisely residual effectivity. -/
theorem bookWPhysicalResidualEffective_iff_ambientInterior_nonempty (hβ : Surjective β) (hP : (P).Nonempty) :
    (∀ a : T, (∀ x : Q, R hβ a x = x) → a = 0) ↔ (interior P).Nonempty := by
  rw [bookWPhysical_interior_nonempty_iff_universalNormals_zero normal bound rows hP,
    ← bookWPhysicalGlobalResidualKernel_eq_bot_iff_universalNormals_zero normal bound rows hβ hP]
  constructor
  · intro h
    apply bot_unique
    intro a ha
    exact AddSubgroup.mem_bot.mpr
      (h a ((bookWPhysicalGlobalResidualKernel_mem_iff normal bound rows hβ a).mp ha))
  · intro h a ha
    have hm : a ∈ N hβ := (bookWPhysicalGlobalResidualKernel_mem_iff normal bound rows hβ a).mpr ha
    rw [h] at hm
    exact AddSubgroup.mem_bot.mp hm

theorem bookWPhysicalResidualFreeLocus_eq_principal_of_effective (hβ : Surjective β) (hP : (P).Nonempty)
    (h : N hβ = ⊥) : {x : Q | ∀ a : T, R hβ a x = x ↔ a = 0} = Y hβ U := by
  ext x
  rw [← bookWPhysicalStabilizer_eq_globalKernel_iff_principalSupport normal bound rows hβ hP x,h]
  constructor
  · intro hx
    apply AddSubgroup.ext
    intro a
    rw [bookWPhysicalResidualStabilizer_mem,AddSubgroup.mem_bot]
    exact hx a
  · intro hx a
    rw [← bookWPhysicalResidualStabilizer_mem normal bound rows hβ x a,hx,AddSubgroup.mem_bot]

#print axioms bookWPhysicalGlobalResidualKernel_mem_iff
#print axioms bookWPhysicalGlobalResidualKernel_eq_top_of_empty
#print axioms bookWPhysicalGlobalResidualKernel_eq_stabilizer_of_principal
#print axioms bookWPhysicalGlobalResidualKernel_eq_periodUniversalSpan
#print axioms bookWPhysicalStabilizer_eq_globalKernel_iff_principalSupport
#print axioms bookWPhysicalGlobalResidualKernel_eq_bot_iff_universalNormals_zero
#print axioms bookWPhysicalResidualEffective_iff_ambientInterior_nonempty
#print axioms bookWPhysicalResidualFreeLocus_eq_principal_of_effective
end CannasHarness.Chapter29LiteralBookWPhysicalResidualKernel

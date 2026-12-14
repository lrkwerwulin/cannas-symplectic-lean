import CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalStabilizerPeriodReflection
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer

private theorem real_not_countable_by_baire (h : Countable ℝ) : False := by
  letI : Countable ℝ := h
  have hd : Dense (⋂ u : ℝ, ({u}ᶜ : Set ℝ)) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton) (fun u => dense_compl_singleton u)
  obtain ⟨u,hu⟩ := hd.nonempty
  exact (mem_iInter.mp hu u) rfl

variable {K : Type} [Fintype K]
local notation "E" => (K → ℝ)
local notation "T" => (K → BookAddCircle)
local notation "PER" => literalBookStockPeriod K
local notation "castZ" => literalBookPeriodCast K

/-- A whole real line in the literal period-one image of a real
subspace is already in that subspace. Modulo it, the would-be
nonzero line would inject into the countable actual period image.
No discrete orbit chart or saturated lattice basis is used. -/
private theorem mem_of_period_line (W : Submodule ℝ E) (v : E)
    (h : ∀ t : ℝ, PER (t • v) ∈ PER '' (W : Set E)) : v ∈ W := by
  classical
  by_contra hne
  let f : ℝ → E ⧸ W := fun t => W.mkQ (t • v)
  let k : (K → ℤ) → E ⧸ W := fun a => W.mkQ (castZ a)
  have hz : W.mkQ v ≠ 0 := fun hv => hne ((Submodule.Quotient.mk_eq_zero W).mp hv)
  have hf : Injective f := by
    intro u t ht
    apply smul_left_injective ℝ hz
    change W.mkQ (u • v) = W.mkQ (t • v) at ht
    simpa only [map_smul] using ht
  have hfk : Set.range f ⊆ Set.range k := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨w,hw,hval⟩ := h t
    have hperiod : PER (t • v - w) = 0 := by rw [map_sub,hval,sub_self]
    obtain ⟨z,hz'⟩ := (literalBookStockPeriod_zero_iff _).mp hperiod
    refine ⟨z,?_⟩
    change W.mkQ (castZ z) = W.mkQ (t • v)
    have hqw : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [← hz',map_sub,hqw,sub_zero]
  have hreal : (Set.univ : Set ℝ).Countable :=
    ((Set.countable_range k).preimage hf).mono (fun t _ => hfk (mem_range_self t))
  exact real_not_countable_by_baire (Set.countable_univ_iff.mp hreal)

variable {F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "H" => bookWPhysicalResidualStabilizer normal bound rows
local notation "W" => literalBookActiveRealSpace normal bound rows

theorem bookWPhysicalFullStabilizer_eq_periodActiveSpace (hβ : Surjective β) (x : Q) :
    (H hβ x : Set T) = PER '' (W (μ hβ x) : Set E) := by
  rw [bookWPhysicalResidualStabilizer_eq_active,literalBookActivePhase_range_eq_period_image]

/-- Recover precisely the real directions whose whole period-one
line fixes the actual original orbit point. A single periodized
value alone would not determine a real direction. -/
theorem bookWPhysicalFullStabilizer_period_line_iff (hβ : Surjective β) (x : Q) (v : E) :
    (∀ t : ℝ, PER (t • v) ∈ H hβ x) ↔ v ∈ W (μ hβ x) := by
  constructor
  · intro h
    apply mem_of_period_line (W (μ hβ x)) v
    intro t
    have h' : PER (t • v) ∈ (H hβ x : Set T) := h t
    rwa [bookWPhysicalFullStabilizer_eq_periodActiveSpace normal bound rows hβ x] at h'
  · intro hv t
    change PER (t • v) ∈ (H hβ x : Set T)
    rw [bookWPhysicalFullStabilizer_eq_periodActiveSpace normal bound rows hβ x]
    exact ⟨t • v,(W (μ hβ x)).smul_mem t hv,rfl⟩

/-- Inclusion of whole actual stabilizers reflects inclusion of
their real active spaces, not merely one direction of containment. -/
theorem bookWPhysicalFullStabilizer_le_iff_activeSpace (hβ : Surjective β) (x y : Q) :
    H hβ x ≤ H hβ y ↔ W (μ hβ x) ≤ W (μ hβ y) := by
  constructor
  · intro h v hv
    exact (bookWPhysicalFullStabilizer_period_line_iff normal bound rows hβ y v).mp
      (fun t => h ((bookWPhysicalFullStabilizer_period_line_iff normal bound rows hβ x v).mpr hv t))
  · intro h a ha
    change a ∈ (H hβ x : Set T) at ha
    change a ∈ (H hβ y : Set T)
    rw [bookWPhysicalFullStabilizer_eq_periodActiveSpace normal bound rows hβ x] at ha
    rw [bookWPhysicalFullStabilizer_eq_periodActiveSpace normal bound rows hβ y]
    exact image_mono h ha

theorem bookWPhysicalFullStabilizer_eq_iff_activeSpace (hβ : Surjective β) (x y : Q) :
    H hβ x = H hβ y ↔ W (μ hβ x) = W (μ hβ y) := by
  let a := bookWPhysicalFullStabilizer_le_iff_activeSpace normal bound rows hβ x y
  let b := bookWPhysicalFullStabilizer_le_iff_activeSpace normal bound rows hβ y x
  exact ⟨fun h => le_antisymm (a.mp h.le) (b.mp h.ge),fun h => le_antisymm (a.mpr h.le) (b.mpr h.ge)⟩

#print axioms bookWPhysicalFullStabilizer_eq_periodActiveSpace
#print axioms bookWPhysicalFullStabilizer_period_line_iff
#print axioms bookWPhysicalFullStabilizer_le_iff_activeSpace
#print axioms bookWPhysicalFullStabilizer_eq_iff_activeSpace
end CannasHarness.Chapter29LiteralBookWPhysicalStabilizerPeriodReflection

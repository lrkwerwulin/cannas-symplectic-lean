import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false
noncomputable section
open Set Function

namespace CannasHarness.DiscreteLatticeRational

/-- A closed discrete additive subgroup that contains the integer
lattice has only rational coordinate vectors. The proof of this
assertion uses a repeated fractional part in the compact unit cube. -/
theorem exists_integer_multiple_of_mem {ι : Type*} [Fintype ι]
    (G : AddSubgroup (ι → ℝ)) [DiscreteTopology G] (hG : IsClosed (G : Set (ι → ℝ)))
    (hInt : ∀ z : ι → ℤ, (fun i ↦ (z i : ℝ)) ∈ G) (x : ι → ℝ) (hx : x ∈ G) :
    ∃ (N : ℤ), N ≠ 0 ∧ ∃ z : ι → ℤ, (N : ℝ) • x = fun i ↦ (z i : ℝ) := by
  let b (n : ℕ) : ι → ℝ := (n : ℝ) • x
  let k (n : ℕ) (i : ι) : ℤ := ⌊b n i⌋
  let z (n : ℕ) : ι → ℝ := fun i ↦ (k n i : ℝ)
  let a (n : ℕ) : ι → ℝ := b n - z n
  have hb (n : ℕ) : b n ∈ G := by
    change (n : ℝ) • x ∈ G
    rw [Nat.cast_smul_eq_nsmul]
    exact G.nsmul_mem hx n
  have ha (n : ℕ) : a n ∈ G := G.sub_mem (hb n) (hInt (k n))
  let S : Set (ι → ℝ) := Icc 0 1 ∩ (G : Set (ι → ℝ))
  have haS (n : ℕ) : a n ∈ S := by
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ha n⟩
    · exact sub_nonneg.mpr (Int.floor_le (b n i))
    · have h := Int.lt_floor_add_one (b n i)
      change b n i - (k n i : ℝ) ≤ 1
      linarith
  have hS : IsCompact S := isCompact_Icc.inter_right hG
  let T : Set G := Subtype.val ⁻¹' S
  have hT : IsCompact T :=
    Topology.IsInducing.isCompact_preimage' Topology.IsEmbedding.subtypeVal.isInducing hS
      (by rw [Subtype.range_coe]; exact inter_subset_right)
  letI : Finite T := hT.finite_of_discrete.to_subtype
  let q (n : ℕ) : T := ⟨⟨a n,ha n⟩,haS n⟩
  have hni : ¬ Injective q := fun h ↦ by letI := Finite.of_injective q h; exact not_finite ℕ
  obtain ⟨m,n,hmn,hneq⟩ := not_injective_iff.mp hni
  have hn : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (fun hh ↦ hneq (Int.ofNat_inj.mp hh))
  refine ⟨(m : ℤ) - (n : ℤ), hn, k m - k n, ?_⟩
  funext i
  have he := congrArg (fun u : T ↦ (u.val.val : ι → ℝ) i) hmn
  change (m : ℝ) * x i - (k m i : ℝ) = (n : ℝ) * x i - (k n i : ℝ) at he
  change (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x i = ((k m i - k n i : ℤ) : ℝ)
  push_cast
  linarith

end CannasHarness.DiscreteLatticeRational

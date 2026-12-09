import CannasHarness.ClosedAddGroupQuotient

set_option autoImplicit false
open Set

namespace CannasHarness.IntegralLineWitness
open ClosedAddGroupQuotient

/-- If a closed subgroup contains the integer lattice and a nonzero real
line, it contains a nonzero real line in an integer direction. The compact
fractional-part cube has only finitely many images in the discrete quotient. -/
theorem exists_integral_line {ι : Type*} [Fintype ι]
    (G : AddSubgroup (ι → ℝ)) (hG : IsClosed (G : Set (ι → ℝ)))
    (hInt : ∀ z : ι → ℤ, (fun i ↦ (z i : ℝ)) ∈ G)
    (v : ι → ℝ) (hv : v ≠ 0) (hline : ∀ t : ℝ, t • v ∈ G) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ t : ℝ, t • (fun i ↦ (z i : ℝ)) ∈ G := by
  classical
  have hv0 : ∃ i, v i ≠ 0 := by
    by_contra! H
    exact hv (funext H)
  obtain ⟨j,hj⟩ := hv0
  let V := linePart G
  let p := V.mkQ
  let A := G.map p.toAddMonoidHom
  letI : DiscreteTopology A := discrete_quotient_linePart G hG
  let w : ι → ℝ := (v j)⁻¹ • v
  have hw1 : w j = 1 := inv_mul_cancel₀ hj
  have hvV : v ∈ V := hline
  have hwV : w ∈ V := V.smul_mem _ hvV
  let b (n : ℕ) : ι → ℝ := (n : ℝ) • w
  let k (n : ℕ) (i : ι) : ℤ := ⌊b n i⌋
  let z (n : ℕ) : ι → ℝ := fun i ↦ (k n i : ℝ)
  let a (n : ℕ) : ι → ℝ := b n - z n
  have hbV (n : ℕ) : b n ∈ V := V.smul_mem _ hwV
  have haG (n : ℕ) : a n ∈ G := G.sub_mem (linePart_le G (hbV n)) (hInt (k n))
  let S : Set (ι → ℝ) := Icc 0 1 ∩ (G : Set (ι → ℝ))
  have haS (n : ℕ) : a n ∈ S := by
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, haG n⟩
    · exact sub_nonneg.mpr (Int.floor_le (b n i))
    · have h := Int.lt_floor_add_one (b n i)
      change b n i - (k n i : ℝ) ≤ 1
      linarith
  have hS : IsCompact S := isCompact_Icc.inter_right hG
  let T : Set G := Subtype.val ⁻¹' S
  have hT : IsCompact T :=
    Topology.IsInducing.isCompact_preimage' Topology.IsEmbedding.subtypeVal.isInducing hS (by rw [Subtype.range_coe]; exact inter_subset_right)
  let f : G → A := fun x ↦ ⟨p x, ⟨x,x.property,rfl⟩⟩
  have hf : Continuous f := (V.isQuotientMap_mkQ.continuous.comp continuous_subtype_val).subtype_mk _
  have hF : (f '' T).Finite := (hT.image hf).finite_of_discrete
  letI : Finite (f '' T) := hF.to_subtype
  let q (n : ℕ) : f '' T :=
    ⟨f ⟨a n,haG n⟩, ⟨⟨a n,haG n⟩,haS n,rfl⟩⟩
  have hni : ¬ Function.Injective q := fun h ↦ by letI := Finite.of_injective q h; exact not_finite ℕ
  obtain ⟨m,n,hmn,hneq⟩ := Function.not_injective_iff.mp hni
  have hp : p (a m) = p (a n) := congrArg (fun x : f '' T ↦ (x.val : (ι → ℝ) ⧸ V)) hmn
  let d : ι → ℤ := k m - k n
  have hcast : (fun i ↦ (d i : ℝ)) = z m - z n := by
    funext i
    exact Int.cast_sub _ _
  have hb0 (l : ℕ) : p (b l) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [V.ker_mkQ]; exact hbV l
  have hdV : (fun i ↦ (d i : ℝ)) ∈ V := by
    rw [hcast, ← V.ker_mkQ]
    change p (z m - z n) = 0
    change p (b m - z m) = p (b n - z n) at hp
    rw [map_sub, map_sub, hb0 m, hb0 n, zero_sub, zero_sub, neg_inj] at hp
    rw [map_sub, hp, sub_self]
  have hk (l : ℕ) : k l j = l := by
    change ⌊(l : ℝ) * w j⌋ = _
    rw [hw1, mul_one, Int.floor_natCast]
  refine ⟨d, fun hd ↦ ?_, hdV⟩
  have hh := congrFun hd j
  change k m j - k n j = 0 at hh
  rw [hk, hk, sub_eq_zero] at hh
  exact hneq (Int.ofNat_inj.mp hh)

end CannasHarness.IntegralLineWitness

import CannasHarness.CodexAIGCChapter26CELowCohomology

/-! §26.3 PDF175:b001,b003 and §26.2 PDF173:b009:
the native first Chevalley cohomology vanishes exactly for a perfect tangent
Lie algebra. No implication from perfectness to H²-vanishing is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch26CEH1

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem commutatorSpan_eq_bracketRangeSpan :
    commutatorSpan (D := D) (G := G) =
      Submodule.span ℝ (range (fun xy : D × D => lieBracketAtUnit (G := G) xy.1 xy.2)) := by
  unfold commutatorSpan
  apply congrArg (Submodule.span ℝ)
  ext z
  exact ⟨fun ⟨a,b,h⟩ => ⟨(a,b),h⟩, fun ⟨⟨a,b⟩,h⟩ => ⟨a,b,h⟩⟩

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem algebraic_annihilator_mem_iff (f : Module.Dual ℝ D) :
    f ∈ (commutatorSpan (D := D) (G := G)).dualAnnihilator ↔
      ∀ X Y : D, f (lieBracketAtUnit (G := G) X Y) = 0 := by
  constructor
  · intro h X Y
    exact (Submodule.mem_dualAnnihilator f).mp h _ (Submodule.subset_span ⟨X,Y,rfl⟩)
  · intro h
    apply (Submodule.mem_dualAnnihilator f).mpr
    have hle : commutatorSpan (D := D) (G := G) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro z ⟨x,y,rfl⟩
      exact h x y
    exact fun z hz => hle hz

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The algebraic H¹-vanishing predicate already used in Thm 26.3 is
precisely perfectness; this direction of the theorem needs no compactness. -/
theorem lieH1Vanishes_iff_perfect :
    LieH1Vanishes (D := D) (G := G) ↔ IsSemisimple (D := D) (G := G) := by
  let S := commutatorSpan (D := D) (G := G)
  change LieH1Vanishes (D := D) (G := G) ↔ _ 
  rw [show IsSemisimple (D := D) (G := G) ↔ S = ⊤ from by
    unfold IsSemisimple
    rw [← commutatorSpan_eq_bracketRangeSpan]]
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    exact h f ((algebraic_annihilator_mem_iff (G := G) f).mp hf)
  · intro h f hf
    have hm : f ∈ S.dualAnnihilator := (algebraic_annihilator_mem_iff (G := G) f).mpr hf
    rwa [h,Submodule.mem_bot] at hm

variable [FiniteDimensional ℝ D]

/-- On the actual first cohomology quotient of V267, vanishing means
exactly the original algebraic H¹-vanishing predicate. -/
theorem nativeCEH1_subsingleton_iff_lieH1Vanishes :
    Subsingleton (NativeCEH1 (D := D) (G := G)) ↔ LieH1Vanishes (D := D) (G := G) := by
  let A := ch26CommutatorAnnihilator (D := D) (G := G)
  rw [(nativeCEH1Equiv (D := D) (G := G)).toEquiv.subsingleton_congr]
  change Subsingleton A ↔ _
  constructor
  · intro h f hf
    let c : D →L[ℝ] ℝ := f.toContinuousLinearMap
    have hc : c ∈ A := hf
    have he := congrArg (fun a : A => a.1) (@Subsingleton.elim A h ⟨c,hc⟩ 0)
    exact LinearMap.ext fun x => DFunLike.congr_fun he x
  · intro h
    refine ⟨fun x y => ?_⟩
    have hzero (a : A) : (a.1 : D →L[ℝ] ℝ) = 0 := by
      have ha : a.1.toLinearMap = 0 := h _ a.2
      apply ContinuousLinearMap.ext
      intro p
      exact DFunLike.congr_fun ha p
    exact Subtype.ext ((hzero x).trans (hzero y).symm)

/-- Genuine H¹ is zero iff the original bracket span is the whole Lie algebra. -/
theorem nativeCEH1_subsingleton_iff_perfect :
    Subsingleton (NativeCEH1 (D := D) (G := G)) ↔ IsSemisimple (D := D) (G := G) :=
  nativeCEH1_subsingleton_iff_lieH1Vanishes.trans lieH1Vanishes_iff_perfect

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The reverse implication of the stated Whitehead equivalence.
Its forward H² assertion is a separate obligation. -/
theorem perfect_of_lieH1H2Vanish :
    LieH1Vanishes (D := D) (G := G) ∧ LieH2Vanishes (D := D) (G := G) →
      IsSemisimple (D := D) (G := G) :=
  fun h => lieH1Vanishes_iff_perfect.mp h.1

#print axioms lieH1Vanishes_iff_perfect
#print axioms nativeCEH1_subsingleton_iff_lieH1Vanishes
#print axioms nativeCEH1_subsingleton_iff_perfect
#print axioms perfect_of_lieH1H2Vanish
end CannasHarness.Smooth.Ch26CEH1

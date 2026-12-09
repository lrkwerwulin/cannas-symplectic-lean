import CannasHarness.CodexAIGCChapter24NativeCommonDiskRefinement
import CannasHarness.CodexAIGCChapter24NativeRefinementQuotientMaps

/-! The actual common linear disk lies over an open neighborhood of the
common orbit in the original quotient, inside both chosen chart images.
The two genuine refinement maps commute over that single space. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}
  {P : E →L[ℝ] (orbitLinear ψ p).range}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

abbrev NativeSmoothOverlapDisk.modelQuotient (S : NativeSmoothOverlapDisk ψ μ p P K) : Type _ :=
  letI := S.modelAction
  Quotient (MulAction.orbitRel (ψ.stabilizer p) S.disk)

abbrev NativeSmoothOverlapDisk.modelClass (S : NativeSmoothOverlapDisk ψ μ p P K)
    (u : S.disk) : S.modelQuotient :=
  letI := S.modelAction
  Quotient.mk (MulAction.orbitRel (ψ.stabilizer p) S.disk) u

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] {η : SymplecticForm E M}

local notation "F" => (D →L[ℝ] ℝ)

/-- Literal orbit quotient of the original Hamiltonian level, with the
original Mathlib quotient topology; no new relation or topology. -/
abbrev nativeLiteralMomentOrbit (hμ : IsMomentMap ψ η μ) (ξ : F) : Type _ :=
  letI := commMomentLevelAction ψ η μ hμ ξ
  Quotient (MulAction.orbitRel G (NativeMomentLevel μ ξ))

abbrev nativeLiteralMomentClass (hμ : IsMomentMap ψ η μ) (ξ : F)
    (x : NativeMomentLevel μ ξ) : nativeLiteralMomentOrbit hμ ξ :=
  letI := commMomentLevelAction ψ η μ hμ ξ
  Quotient.mk (MulAction.orbitRel G (NativeMomentLevel μ ξ)) x

/-- A proof record for the exact, previously constructed topological
quotient chart. It retains the actual projection equation. -/
structure NativeDiskQuotientChart (S : NativeSmoothOverlapDisk ψ μ p P K)
    (hμ : IsMomentMap ψ η μ) (ξ : F) (hξ : μ p = ξ) where
  target : Set (nativeLiteralMomentOrbit hμ ξ)
  open_target : IsOpen target
  contains_center : nativeLiteralMomentClass hμ ξ ⟨p,hξ⟩ ∈ target
  homeo : S.modelQuotient ≃ₜ target
  project : ∀ u : S.disk, (homeo (S.modelClass u)).val =
    nativeLiteralMomentClass hμ ξ (S.toLevel hξ u)

theorem exists_nativeDiskQuotientChartRecord
    (S : NativeSmoothOverlapDisk ψ μ p P K) (hμ : IsMomentMap ψ η μ) (ξ : F) (hξ : μ p = ξ) :
    Nonempty (NativeDiskQuotientChart S hμ ξ hξ) := by
  obtain ⟨U,hU,hp,c,hc⟩ := S.exists_nativeQuotientChart (hμ := hμ) ξ hξ
  exact ⟨⟨U,hU,hp,c,hc⟩⟩

/-- Every point of a certified open image is represented by a point of
the original disk, with its exact class in the original level quotient. -/
theorem NativeDiskQuotientChart.exists_representative
    {S : NativeSmoothOverlapDisk ψ μ p P K}
    {hμ : IsMomentMap ψ η μ} {ξ : F} {hξ : μ p = ξ}
    (c : NativeDiskQuotientChart S hμ ξ hξ)
    (q : nativeLiteralMomentOrbit hμ ξ) (hq : q ∈ c.target) :
    ∃ u : S.disk, nativeLiteralMomentClass hμ ξ (S.toLevel hξ u) = q := by
  let r := c.homeo.symm ⟨q,hq⟩
  let u : S.disk := Quotient.out r
  have he : S.modelClass u = r := Quotient.out_eq r
  have hv : (c.homeo (S.modelClass u)).val = q := by
    rw [he]
    exact congrArg Subtype.val (c.homeo.apply_symm_apply ⟨q,hq⟩)
  exact ⟨u,(c.project u).symm.trans hv⟩

variable [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space M]
  {p₁ p₂ : M}
  {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range} {P₂ : E →L[ℝ] (orbitLinear ψ p₂).range}
  {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]

/-- At a regular point of an actual overlap of two given quotient
charts, construct a third genuine averaged disk with the true point
stabilizer, actual equivariant smooth embeddings into both original
models, and its own certified chart onto one open neighborhood
contained in both original quotient chart images. The two induced
quotient arrows are also open embeddings, and agree exactly over the
literal original quotient. -/
theorem exists_nativeCommonDiskRefinement_at_overlap
    (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂)
    (hμ : IsMomentMap ψ η μ) (ξ : F) (h₁ : μ p₁ = ξ) (h₂ : μ p₂ = ξ)
    (c₁ : NativeDiskQuotientChart S₁ hμ ξ h₁) (c₂ : NativeDiskQuotientChart S₂ hμ ξ h₂)
    (u : S₁.disk) (v : S₂.disk)
    (hsame : nativeLiteralMomentClass hμ ξ (S₁.toLevel h₁ u) =
      nativeLiteralMomentClass hμ ξ (S₂.toLevel h₂ v))
    (hreg : Function.Surjective (momentLinear (E := E) μ (S₁.param u.val))) :
    let z := S₁.param u.val
    let hz : μ z = ξ := (S₁.level_and_zero u.val u.property).1.trans h₁
    ∃ g : G, ψ.action g z = S₂.param v.val ∧
      ∃ P₀ : E →L[ℝ] (orbitLinear ψ z).range,
        let K₀ := momentCutKernel μ z P₀
        ∃ S₀ : NativeSmoothOverlapDisk ψ μ z P₀ K₀,
          (∀ h, S₀.linear h = momentCutTangent ψ η μ hμ z P₀ S₀.keepsGauge h) ∧
          letI : Finite ↥(ψ.stabilizer z) := stabilizer_finite_of_moment_regular ψ η μ hμ z hreg
          letI : Fintype ↥(ψ.stabilizer z) := Fintype.ofFinite _
          ∃ δ : ℝ, 0 < δ ∧ S₀.disk = {w | finiteAveragedInner S₀.linear toEuclidean w w < δ} ∧
            ∃ (e₁ : NativeDiskRefinementEmbedding S₀ S₁) (e₂ : NativeDiskRefinementEmbedding S₀ S₂),
              e₁.transporter = 1 ∧ e₂.transporter = g ∧ e₁.map 0 = u.val ∧ e₂.map 0 = v.val ∧
              ∃ c₀ : NativeDiskQuotientChart S₀ hμ ξ hz,
                c₀.target ⊆ c₁.target ∩ c₂.target ∧
                nativeLiteralMomentClass hμ ξ (S₁.toLevel h₁ u) ∈ c₀.target ∧
                IsOpenEmbedding e₁.quotientMap ∧ IsOpenEmbedding e₂.quotientMap ∧
                ∀ q : S₀.modelQuotient,
                  (c₁.homeo (e₁.quotientMap q)).val = (c₀.homeo q).val ∧
                  (c₂.homeo (e₂.quotientMap q)).val = (c₀.homeo q).val := by
  dsimp only
  let z := S₁.param u.val
  have hz : μ z = ξ := (S₁.level_and_zero u.val u.property).1.trans h₁
  obtain ⟨g,hg,_⟩ := exists_nativeOverlapLift_of_quotient_eq (hμ := hμ) S₁ S₂ ξ h₁ h₂ u v hsame
  obtain ⟨P₀,S₀,hA,δ,hδ,hDisk,e₁,e₂,he₁,he₂,h0₁,h0₂⟩ :=
    exists_nativeCommonDiskRefinement S₁ S₂ hμ u.val u.property v.val v.property g hg hreg
  obtain ⟨c₀⟩ := exists_nativeDiskQuotientChartRecord S₀ hμ ξ hz
  obtain ⟨hU₁,hE₁,hQ₁⟩ := e₁.quotientMap_openEmbedding_and_commutes hμ ξ hz h₁
    c₀.target c₁.target c₀.open_target c₁.open_target c₀.homeo c₁.homeo c₀.project c₁.project
  obtain ⟨hU₂,hE₂,hQ₂⟩ := e₂.quotientMap_openEmbedding_and_commutes hμ ξ hz h₂
    c₀.target c₂.target c₀.open_target c₂.open_target c₀.homeo c₂.homeo c₀.project c₂.project
  exact ⟨g,hg,P₀,S₀,hA,δ,hδ,hDisk,e₁,e₂,he₁,he₂,h0₁,h0₂,c₀,
    subset_inter hU₁ hU₂,c₀.contains_center,hE₁,hE₂,fun q ↦ ⟨hQ₁ q,hQ₂ q⟩⟩

end CannasHarness.Smooth.Ch24FiniteSlice

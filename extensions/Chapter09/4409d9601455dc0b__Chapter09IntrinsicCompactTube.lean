import CannasHarness.Chapter09GeneralCompactNormalTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09IntrinsicCompactTube

section RestrictActualInverse
variable {E F H K X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]

/-- Restrict a genuine smooth partial inverse to its ACTUAL open source
and target. The resulting inverse is between the open subsets, not a
fictional total ambient inverse when the source is empty. -/
def openSubsetDiffeomorph (e : PartialDiffeomorph I J X Y ∞) :
    (⟨e.source,e.open_source⟩ : TopologicalSpace.Opens X) ≃ₘ⟮I,J⟯
      (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens Y) := by
  let U : TopologicalSpace.Opens X := ⟨e.source,e.open_source⟩
  let V : TopologicalSpace.Opens Y := ⟨e.target,e.open_target⟩
  let h : U≃ₜV := e.toOpenPartialHomeomorph.toHomeomorphSourceTarget
  refine { h.toEquiv with contMDiff_toFun := ?_,contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff V h).mp
    exact e.contMDiffOn_toFun.comp_contMDiff (contMDiff_subtype_val (I := I) (U := U) (n := ∞)) (fun x=>x.property)
  · apply (ContMDiff.subtypeVal_comp_iff U h.symm).mp
    exact e.contMDiffOn_invFun.comp_contMDiff (contMDiff_subtype_val (I := J) (U := V) (n := ∞)) (fun x=>x.property)
end RestrictActualInverse

open Ch09GeneralNormalAtlas
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)

/-- The faithful intrinsic ORIGINAL compact tubular theorem, INCLUDING
the empty submanifold, in arbitrary codimension. There is no Nonempty N
hypothesis and no symplectic/Lagrangian assumption. -/
theorem compact_intrinsic_normal_tubular (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
      (_ : ∀ p : N,S.inclusion p∈V)
      (ψ : U≃ₘ⟮IE,IE⟯V),
      ∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=S.inclusion p := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  rcases isEmpty_or_nonempty N with hN | hN
  · letI := hN
    refine ⟨⊥,⊥,(fun p=>isEmptyElim p),(fun p=>isEmptyElim p),?_,(fun p=>isEmptyElim p)⟩
    exact Ch09EmptyTubeRepresentation.empty_open_diffeomorph (F := E)
      (N := OrthogonalNormalBundle S g) (M := M)
  · letI := hN
    obtain ⟨e,he⟩ := Ch09GeneralCompactNormalTube.exists_compact_normal_tube S g
    let U : TopologicalSpace.Opens (OrthogonalNormalBundle S g) := ⟨e.source,e.open_source⟩
    let V : TopologicalSpace.Opens M := ⟨e.target,e.open_target⟩
    have hz (p : N) : orthogonalNormalPoint (S := S) (g := g) p 0∈U := (he p).1
    have hi (p : N) : S.inclusion p∈V := by
      have h := e.toOpenPartialHomeomorph.map_source (hz p)
      change e (orthogonalNormalPoint p 0)∈V at h
      rwa [(he p).2] at h
    exact ⟨U,V,hz,hi,openSubsetDiffeomorph IE IE e,fun p=>(he p).2⟩

#print axioms openSubsetDiffeomorph
#print axioms compact_intrinsic_normal_tubular
end CannasHarness.Smooth.Ch09IntrinsicCompactTube

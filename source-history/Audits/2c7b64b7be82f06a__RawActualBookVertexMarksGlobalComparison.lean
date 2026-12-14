import CannasHarness.Chapter28ActualOriginalBookVertexMarksGlobalComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualBookVertexMarksGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualBookMinimalActiveFace
open CannasHarness.Chapter28ActualBookVertexInActiveFace
open CannasHarness.Chapter28ActualBookAllFaceMarksFromVertices
open CannasHarness.Chapter28ActualOriginalBookVertexMarksGlobalComparison

section ActualRankTwoFace
local notation "V₂" => ((Fin 2 → ℝ) →L[ℝ] ℝ)
private def rays (i : Fin 2) : Fin 2 → ℤ := Pi.basisFun ℤ (Fin 2) i
private def sidePoint : V₂ := -(ContinuousLinearMap.proj (R:=ℝ)
  (φ:=fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
local notation "L" => (fun i ↦ realIntegerLatticePoint (rays i))
local notation "U" => (Finset.univ : Finset (Fin 2))
local notation "P₂" => finiteHalfspacePolytope L (fun _ ↦ 0) U
local notation "F₂" => actualFiniteActiveFace L (fun _ ↦ 0) U
local notation "Mark₂" => ActualBookActiveIntegralMarkAt rays (fun _ ↦ 0) U

private theorem rays_real (i : Fin 2) : L i = Pi.basisFun ℝ (Fin 2) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [realIntegerLatticePoint,rays]
  · simp [realIntegerLatticePoint,rays,h]

private theorem sidePoint_axis0 : sidePoint (L 0) = 0 := by
  rw [rays_real]
  norm_num [sidePoint,Pi.single_apply]

private theorem sidePoint_axis1 : sidePoint (L 1) = -1 := by
  rw [rays_real]
  simp [sidePoint]

private theorem sidePoint_feasible : sidePoint ∈ P₂ := by
  intro i _
  fin_cases i
  · exact sidePoint_axis0.le
  · exact sidePoint_axis1.le.trans (by norm_num)

private theorem zero_original_vertex : (0 : V₂) ∈ Set.extremePoints ℝ P₂ := by
  have hSingleton : F₂ (0 : V₂) = {(0 : V₂)} := by
    ext q
    constructor
    · intro hq
      apply mem_singleton_iff.mpr
      apply ContinuousLinearMap.coe_injective
      apply (Pi.basisFun ℝ (Fin 2)).ext
      intro i
      change q (Pi.basisFun ℝ (Fin 2) i) = 0
      rw [←rays_real i]
      exact hq.2 i (Finset.mem_univ _) rfl
    · rintro rfl
      exact actualFiniteActiveFace_center L (fun _ ↦ 0) U 0 (fun _ _ ↦ le_rfl)
  have hF := actualFiniteActiveFace_isExtreme L (fun _ ↦ 0) U (0 : V₂)
  rw [hSingleton] at hF
  exact isExtreme_singleton.mp hF

private theorem zero_book_mark : Mark₂ (0 : V₂) :=
  .ofBasis ((Pi.basisFun ℤ (Fin 2)).reindex (Equiv.sumEmpty (Fin 2) Empty).symm) id
    (fun i ↦ Finset.mem_univ i) (fun i ↦ by simp [rays,Basis.reindex_apply])
    (fun _ ↦ rfl) (fun i _ _ ↦ ⟨i,rfl⟩)

/-- This actual rank-two face contains a nonvertex with a genuinely
inactive second row. Its integral marking is inherited from the
same real vertex and unchanged integral axes, not input at the
nonvertex. No compactness of this literal quadrant is assumed. -/
theorem raw_rank_two_nonvertex_inherits_actual_vertex_mark :
    (0 : V₂) ∈ Set.extremePoints ℝ P₂ ∧
    (0 : V₂) ∈ F₂ sidePoint ∧ sidePoint ∈ P₂ ∧
    sidePoint (L 1) < 0 ∧ sidePoint ∉ Set.extremePoints ℝ P₂ ∧ Mark₂ sidePoint := by
  have hTwo : (2:ℝ) • sidePoint ∈ P₂ := by
    intro i hi
    change 2 * sidePoint (L i) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sidePoint_feasible i hi)
  have hSeg : sidePoint ∈ openSegment ℝ 0 ((2:ℝ) • sidePoint) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext x
    change (1/2:ℝ)*0 + (1/2:ℝ)*(2*sidePoint x) = sidePoint x
    ring
  have hZero : (0 : V₂) ∈ P₂ := extremePoints_subset zero_original_vertex
  have hZeroFace : (0 : V₂) ∈ F₂ sidePoint := ⟨hZero,fun _ _ _ ↦ rfl⟩
  refine ⟨zero_original_vertex,hZeroFace,sidePoint_feasible,by rw [sidePoint_axis1]; norm_num,
    ?_,actualBookMark_of_active_subset rays (fun _ ↦ 0) U zero_book_mark hZeroFace.2⟩
  intro hNot
  have hEq := (mem_extremePoints_iff_left.mp hNot).2 _ hZero _ hTwo hSeg
  have hEval := congrArg (fun f : V₂ ↦ f (L 1)) hEq
  change 0 = sidePoint (L 1) at hEval
  rw [sidePoint_axis1] at hEval
  norm_num at hEval

theorem raw_rank_two_actual_compact_face_original_vertex
    (normal : Fin 4 → (Fin 2 → ℝ)) (bound : Fin 4 → ℝ)
    (hP : IsCompact (finiteHalfspacePolytope normal bound Finset.univ))
    (q : V₂) (hq : q ∈ finiteHalfspacePolytope normal bound Finset.univ) :
    ∃ v ∈ (finiteHalfspacePolytope normal bound Finset.univ).extremePoints ℝ,
      v ∈ actualFiniteActiveFace normal bound Finset.univ q ∧
      ∀ A : Set V₂, IsExtreme ℝ (finiteHalfspacePolytope normal bound Finset.univ) A →
        q ∈ A → v ∈ A := by
  obtain ⟨v,hv,hvF⟩ := actualFiniteActiveFace_has_original_vertex normal bound Finset.univ hP q hq
  exact ⟨v,hv,hvF,fun _ hA hqA ↦ actualFiniteActiveFace_least normal bound Finset.univ q hq hA hqA hvF⟩

#print axioms raw_rank_two_nonvertex_inherits_actual_vertex_mark
#print axioms raw_rank_two_actual_compact_face_original_vertex
end ActualRankTwoFace

variable {F E E' M P : Type}
local notation "N" => Fin 3
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "Q" => ((N → ℝ) →L[ℝ] ℝ)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ,E') ∞ P]
  [T2Space P] [CompactSpace P] [PreconnectedSpace P]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Original rank-three compact effective data and the precise
vertex-only book marking assumptions, with full native inverse and
pullback. There are no all-point raw tubes, normalized charts,
or local comparison data in the inputs. -/
theorem raw_rankThree_global_from_only_book_vertices_and_initialMarks
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (hEff₀ : ∀ g : G, (∀ x : M, ψ.action g x = x) → g = 1) (hDim₀ : finrank ℝ E = 6)
    (φ : SmoothAction D G E' P) (ζ : SymplecticForm E' P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hEff₁ : ∀ g : G, (∀ y : P, φ.action g y = y) → g = 1) (hDim₁ : finrank ℝ E' = 6)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hi : (interior (finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)).Nonempty)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V)))
    (hMark₀ : ∀ p : M, ActualInitialFullStockMark ψ p)
    (hMark₁ : ∀ q : P, ActualInitialFullStockMark φ q)
    (hVertices : ∀ v ∈ (finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows).extremePoints ℝ,
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    range μ = range ν ∧
      (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, (∀ x : M, e.symm (e x) = x ∧ ν (e x) = μ x) ∧
        (∀ y : P, e (e.symm y) = y) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  obtain ⟨hEq,hStab,e,hS,hT,hm,hEqv,hForm⟩ := exists_actualNativeFullComparison_ofIndependentOriginalVertexMarks
    ψ Ω μ hψ hμ hEff₀ (by simpa only [Fintype.card_fin] using hDim₀)
    φ ζ ν hφ hν hEff₁ (by simpa only [Fintype.card_fin] using hDim₁)
    normals bound rows hImage₀ hImage₁ hi hConn₀ hConn₁ hMark₀ hMark₁ hVertices
  exact ⟨hEq,hStab,e,fun x ↦ ⟨e.left_inv (hS.symm ▸ mem_univ x),hm x⟩,
    (fun y ↦ e.right_inv (hT.symm ▸ mem_univ y)),hEqv,hForm⟩

#print axioms raw_rankThree_global_from_only_book_vertices_and_initialMarks
end RawActualBookVertexMarksGlobalComparison

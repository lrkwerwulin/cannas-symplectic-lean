import CannasHarness.Chapter28ActualNativeComparisonAtlas
import CannasHarness.Chapter28ActualRawMarkedTubeComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualRawMarkedComparisonReachedAtlas
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra

variable {ι N E F M P:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

variable (I J Y Y':ι→Type)
  [∀i,Fintype (I i)] [∀i,Fintype (J i)] [∀i,DecidableEq (I i)]
  [∀i,NormedAddCommGroup (Y i)] [∀i,NormedSpace ℝ (Y i)] [∀i,FiniteDimensional ℝ (Y i)]
  [∀i,NormedAddCommGroup (Y' i)] [∀i,NormedSpace ℝ (Y' i)] [∀i,FiniteDimensional ℝ (Y' i)]

/-- Construct the actual reached saturation from a family of
genuine local raw witnesses for two fixed original systems. Each
index can have its own slice rank, free rank, marked lattice
basis, stabilizer, and native free model. No local comparison,
open cover or unverified extra center is supplied. -/
theorem exists_actualRawMarkedComparisonReachedAtlas
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (hη:ψ.IsSymplectic η)
    (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (hζ:φ.IsSymplectic ζ)
    (ν:P→V) (hν:IsMomentMap φ ζ ν)
    (B:∀i:ι,Basis (I i⊕J i) ℤ (N→ℤ)) (R:∀i:ι,Basis (I i⊕J i) ℝ (N→ℝ))
    (hR:∀i:ι,∀k:I i⊕J i,realIntegerLatticePoint (B i k)=R i k)
    (H:ι→Subgroup G) (χ:∀i:ι,H i≃*(I i→Circle))
    (hMark:∀i:ι,∀a:I i→Circle,((χ i).symm a).val=integerTorusHom (fun n k↦B i (Sum.inl k) n) a)
    (A₀:∀i:ι,ActualRawMarkedStockTube (Y:=Y i) (B i) (R i) ψ η)
    (A₁:∀i:ι,ActualRawMarkedStockTube (Y:=Y' i) (B i) (R i) φ ζ)
    (hCenter:∀i:ι,μ ((A₀ i).chart (1,0))=ν ((A₁ i).chart (1,0)))
    (hConn₀:∀i:ι,IsPreconnected (μ ⁻¹' ({μ ((A₀ i).chart (1,0))}:Set V)))
    (hConn₁:∀i:ι,IsPreconnected (ν ⁻¹' ({ν ((A₁ i).chart (1,0))}:Set V))) :
    ∃A:ActualNativeComparisonAtlas ι ψ.action φ.action μ ν η.form ζ.form,
      (∀i:ι,μ ((A₀ i).chart (1,0))∈A.windows i ∧
        (A₀ i).chart (1,0)∈(A.arrows i).source ∧
        (A₁ i).chart (1,0)∈(A.arrows i).target ∧ μ ((A₀ i).chart (1,0))∈A.attained) ∧
      IsOpen A.source ∧ IsOpen A.target ∧ A.attained=ν '' A.target := by
  let c : ι→V := fun i↦μ ((A₀ i).chart (1,0))
  have h (i:ι) :
      ∃O:Set V,∃e:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞,
        c i∈O ∧ ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O e := by
    obtain ⟨O,e,hO,hc,hS,hT,hs,ht,hp⟩ :=
      exists_actualRawStockMarkedSaturatedComparison (B i) (R i) (hR i) (H i) (χ i) (hMark i)
        ψ η hη μ hμ φ ζ hζ ν hν (A₀ i) (A₁ i) (hCenter i) (hConn₀ i) (hConn₁ i)
    exact ⟨O,e,hc,actualNativeSaturatedComparison_ofTimeOneData ψ.action φ.action μ ν η.form ζ.form O e
      hO hS hT hs ht hp⟩
  obtain ⟨A,hA⟩ := exists_actualNativeComparisonAtlas_of_centerWitnesses c h
  refine ⟨A,?_,A.source_target_open.1,A.source_target_open.2,A.attained_eq_target.1⟩
  intro i
  have h₀ := ((A.checked i).source_iff ((A₀ i).chart (1,0))).mpr (hA i)
  have h₁ := ((A.checked i).target_iff ((A₁ i).chart (1,0))).mpr ((hCenter i) ▸ hA i)
  exact ⟨hA i,h₀,h₁,A.mem_attained_of_center i ((A₀ i).chart (1,0)) (hA i)⟩

#print axioms exists_actualRawMarkedComparisonReachedAtlas
end CannasHarness.Chapter28ActualRawMarkedComparisonReachedAtlas

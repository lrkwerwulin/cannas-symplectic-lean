import CannasHarness.Chapter28ActualIndependentlyMarkedAffineComparison
import CannasHarness.Chapter28ActualRawMarkedTubeComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualIndependentlyMarkedRawTubeComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalAffineChartFromRawTube
open CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Chapter28ActualIndependentlyMarkedAffineComparison

variable {N I J I' J' Y Y' E E' M M':Type}
  [Fintype N] [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [DecidableEq I] [DecidableEq I']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "A" => (I→Circle)
local notation "A'" => (I'→Circle)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace (CircleProductModel J) (J→Circle) := standardCircleProductChartedSpace J
local instance freeAtlas' : ChartedSpace (CircleProductModel J') (J'→Circle) :=
  standardCircleProductChartedSpace J'

/-- From independently unnormalized original marked native tubes over the
same moment image and attained center, construct an actual equivariant
symplectic comparison on both exact full moment-preimage windows.
The two marks may have different index types, stabilizers and free
complements in the input. All matching, affine normalization and
saturation are established; the existence of the raw tubes at arbitrary
orbits and global gluing are not consequences of this statement. -/
theorem exists_actualIndependentRawMarkedStockSaturatedComparison
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hη:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ) (hCv:Convex ℝ (range μ))
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (H:Subgroup G) (χ:H≃*A)
    (hMark:∀t:A,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (T:ActualRawMarkedStockTube (Y:=Y) B R ψ η)
    (ψ':SmoothAction Dɢ G E' M') (η':SymplecticForm E' M') (μ':M'→V)
    (hη':ψ'.IsSymplectic η') (hμ':IsMomentMap ψ' η' μ')
    (B':Basis (I'⊕J') ℤ (N→ℤ)) (R':Basis (I'⊕J') ℝ (N→ℝ))
    (hR':∀i:I'⊕J',realIntegerLatticePoint (B' i)=R' i)
    (H':Subgroup G) (χ':H'≃*A')
    (hMark':∀t:A',(χ'.symm t).val=integerTorusHom (fun n i↦B' (Sum.inl i) n) t)
    (T':ActualRawMarkedStockTube (Y:=Y') B' R' ψ' η')
    (hImage:range μ=range μ') (hCenter:μ (T.chart (1,0))=μ' (T'.chart (1,0)))
    (hConn:IsPreconnected (μ ⁻¹' ({μ (T.chart (1,0))}:Set V)))
    (hConn':IsPreconnected (μ' ⁻¹' ({μ' (T'.chart (1,0))}:Set V))) :
    ∃ O:Set V,∃ e:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M M' ∞,
      IsOpen O ∧ μ (T.chart (1,0))∈O ∧ e.source=μ ⁻¹' O ∧ e.target=μ' ⁻¹' O ∧
      (∀g:G,∀x∈e.source,ψ.action g x∈e.source ∧ e (ψ.action g x)=ψ'.action g (e x)) ∧
      (∀g:G,∀y∈e.target,ψ'.action g y∈e.target) ∧
      ∀x∈e.source,μ' (e x)=μ x ∧
        Form.pullback (E:=E) (F:=E') (e:M→M') η'.form x=η.form x := by
  letI : FiniteDimensional ℝ Y :=
    FiniteDimensional.of_injective T.freePairing.toLinearMap T.freePairing.injective
  letI : FiniteDimensional ℝ Y' :=
    FiniteDimensional.of_injective T'.freePairing.toLinearMap T'.freePairing.injective
  obtain ⟨_,_,_,C,_,_,hZ⟩ := exists_actualOriginalStockAffineChartFromRawTube ψ η hη μ hμ
    B R hR H χ hMark T.chart T.axis T.equivariant T.freePairing T.signed_free T.positive_complex
  obtain ⟨_,_,_,C',_,_,hZ'⟩ := exists_actualOriginalStockAffineChartFromRawTube ψ' η' hη' μ' hμ'
    B' R' hR' H' χ' hMark' T'.chart T'.axis T'.equivariant T'.freePairing T'.signed_free T'.positive_complex
  have e₀ : C.nativeChart (1,0,0)=T.chart (1,0) := hZ 1
  have e₁ : C'.nativeChart (1,0,0)=T'.chart (1,0) := hZ' 1
  have hC : μ (C.nativeChart (1,0,0))=μ' (C'.nativeChart (1,0,0)) := by rw [e₀,e₁,hCenter]
  have hF₀ : IsPreconnected (μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set V)) := by rw [e₀]; exact hConn
  have hF₁ : IsPreconnected (μ' ⁻¹' ({μ' (C'.nativeChart (1,0,0))}:Set V)) := by rw [e₁]; exact hConn'
  obtain ⟨O,e,hO,hp,hS,hT,hEq,hInv,hFinal⟩ :=
    exists_actualIndependentlyMarkedStockSaturatedComparison ψ η μ hη hμ hCv B R hR H χ hMark
      ψ' η' μ' hη' hμ' B' R' hR' H' χ' hMark' 1 one_pos C C' hImage hC hF₀ hF₁
  rw [e₀] at hp
  exact ⟨O,e,hO,hp,hS,hT,hEq,hInv,hFinal⟩

#print axioms exists_actualIndependentRawMarkedStockSaturatedComparison
end CannasHarness.Chapter28ActualIndependentlyMarkedRawTubeComparison

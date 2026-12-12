import CannasHarness.Chapter28ActualStockAffineRemarking
import CannasHarness.Chapter28ActualSameImageActiveMark
import CannasHarness.Chapter28ActualStockMarkedSaturatedComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualIndependentlyMarkedAffineComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockAffineRemarking
open CannasHarness.Chapter28ActualSameImageActiveMark
open CannasHarness.Chapter28ActualStockMarkedSaturatedComparison

variable {N I J I' J' Y Y' E E' M M':Type}
  [Fintype N] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "L" => (J→Circle)
local notation "A" => (I→Circle)
local notation "A'" => (I'→Circle)
local notation "W" => (I→ℂ)
local notation "W'" => (I'→ℂ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance newFreeAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance oldFreeAtlas : ChartedSpace (CircleProductModel J') (J'→Circle) :=
  standardCircleProductChartedSpace J'

/-- A genuine saturated native original-to-original symplectic
comparison starting from independently marked original affine charts
over the same full convex moment image. No common active subgroup,
basis, rank, free complement, orbitwise chart germ, or symplectic
transition is supplied. The previous native relative Moser proof is
applied after actually obtaining the common mark and smooth chart. -/
theorem exists_actualIndependentlyMarkedStockSaturatedComparison
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hη:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ) (hCv:Convex ℝ (range μ))
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (H:Subgroup G) (χ:H≃*A)
    (hMark:∀t:A,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (ψ':SmoothAction Dɢ G E' M') (η':SymplecticForm E' M') (μ':M'→V)
    (hη':ψ'.IsSymplectic η') (hμ':IsMomentMap ψ' η' μ')
    (B':Basis (I'⊕J') ℤ (N→ℤ)) (R':Basis (I'⊕J') ℝ (N→ℝ))
    (hR':∀i:I'⊕J',realIntegerLatticePoint (B' i)=R' i)
    (H':Subgroup G) (χ':H'≃*A')
    (hMark':∀t:A',(χ'.symm t).val=integerTorusHom (fun n i↦B' (Sum.inl i) n) t)
    (γ:ℝ) (hγ:0<γ)
    (C:ActualStockMixedAffineChart Y B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) γ ψ μ)
    (C':ActualStockMixedAffineChart Y' B' R' H' (actualFullStockCharacterRepresentation I' H' χ'.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W') (Equiv.refl I') γ ψ' μ')
    (hImage:range μ=range μ')
    (hCenter:μ (C.nativeChart (1,0,0))=μ' (C'.nativeChart (1,0,0)))
    (hConn:IsPreconnected (μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set V)))
    (hConn':IsPreconnected (μ' ⁻¹' ({μ' (C'.nativeChart (1,0,0))}:Set V))) :
    ∃ O:Set V,∃ e:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M M' ∞,
      IsOpen O ∧ μ (C.nativeChart (1,0,0))∈O ∧ e.source=μ ⁻¹' O ∧ e.target=μ' ⁻¹' O ∧
      (∀g:G,∀x∈e.source,ψ.action g x∈e.source ∧ e (ψ.action g x)=ψ'.action g (e x)) ∧
      (∀g:G,∀y∈e.target,ψ'.action g y∈e.target) ∧
      ∀x∈e.source,μ' (e x)=μ x ∧
        Form.pullback (E:=E) (F:=E') (e:M→M') η'.form x=η.form x := by
  let ρ := actualFullStockCharacterRepresentation I H χ.toMonoidHom
  let ρ' := actualFullStockCharacterRepresentation I' H' χ'.toMonoidHom
  let P := ContinuousLinearEquiv.refl ℝ W
  let P' := ContinuousLinearEquiv.refl ℝ W'
  have hP (g:H) (w:W) (i:I) : P (ρ g w) i=(χ g i:ℂ)*P w i := rfl
  have hP' (g:H') (w:W') (i':I') : P' (ρ' g w) i'=(χ' g i':ℂ)*P' w i' := rfl
  have hM (t:A) : (χ.symm (fun k↦t ((Equiv.refl I).symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) t := hMark t
  have hM' (t:A') : (χ'.symm (fun k↦t ((Equiv.refl I').symm k))).val=
      integerTorusHom (fun n i↦B' (Sum.inl i) n) t := hMark' t
  obtain ⟨q,hq,_,_⟩ := actualOriginalSameMomentImage_matchesActiveMark
    ψ η μ hμ hCv H χ ρ P (Equiv.refl I) B R hR hM γ hγ hP C hConn
    ψ' η' μ' hμ' H' χ' ρ' P' (Equiv.refl I') B' R' hR' hM' γ hγ hP' C' hConn' hImage hCenter
  obtain ⟨C₁,_,hAxis⟩ := exists_actualStockAffineChart_change_mark q ψ' η' μ' hμ'
    B B' R R' hR hR' hq H H' χ χ' hMark hMark' γ C'
  have h1 : C₁.nativeChart (1,0,0)=C'.nativeChart (1,0,0) := by
    rw [hAxis 1,map_one]
  have hC : μ (C.nativeChart (1,0,0))=μ' (C₁.nativeChart (1,0,0)) := h1.symm ▸ hCenter
  have hK : IsPreconnected (μ' ⁻¹' ({μ' (C₁.nativeChart (1,0,0))}:Set V)) := by
    rw [h1]
    exact hConn'
  exact exists_actualStockMarkedSaturatedComparison ψ η μ hη hμ ψ' η' μ' hη' hμ'
    H χ ρ P (Equiv.refl I) B R γ hγ.ne' hR hM hP C C₁ hC hConn hK

#print axioms exists_actualIndependentlyMarkedStockSaturatedComparison
end CannasHarness.Chapter28ActualIndependentlyMarkedAffineComparison

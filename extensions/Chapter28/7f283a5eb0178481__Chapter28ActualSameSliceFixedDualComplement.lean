import CannasHarness.Chapter28ActualOrbitIsotropicDualSection
import CannasHarness.Chapter28ActualOriginalWeightComplementFixed

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualSameSliceFixedDualComplement
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
open CannasHarness.Chapter28ActualOrbitIsotropicDualSection
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A true radial dual complement for the SAME chosen symplectic
weight slice. The exact signed pairing picks a section, then the
native half-skew correction makes its image isotropic without
altering either the orbit tangent or the complex weight slice. -/
theorem exists_sameSliceIsotropicSupplement
    (B:BilinForm ℝ E) (hAlt:B.IsAlt) (hND:B.Nondegenerate)
    (U W:Submodule ℝ E) (hU:U≤Uᵒ[B]) (hSum:U⊔W=Uᵒ[B])
    (hW:IsCompl W (Wᵒ[B])) :
    ∃Y:Submodule ℝ E,
      Y≤Wᵒ[B] ∧ Y≤Yᵒ[B] ∧ Disjoint Y W ∧ IsCompl U (Y⊔W) ∧ U⊔Y=Wᵒ[B] := by
  let Z := Wᵒ[B]
  have hWU : W≤Uᵒ[B] := hSum ▸ le_sup_right
  have hUZ : U≤Z := fun u hu w hw↦hAlt.isRefl u w (hWU hw u hu)
  let d := actualOrbitDualRead B U Z
  have hSurj : d.range=⊤ :=
    LinearMap.range_eq_top.mpr (actualOrbitDualRead_surjective B hND hAlt.isRefl U W hWU hW)
  obtain ⟨s,hs⟩ := d.exists_rightInverse_of_surjective hSurj
  let S := s.toLinearMap
  have hS (f:U→L[ℝ]ℝ) : d (S f)=f :=
    congrArg (fun a:(U→L[ℝ]ℝ)→L[ℝ](U→L[ℝ]ℝ)↦a f) hs
  let T := actualOrbitIsotropicCorrection B U Z hUZ S
  obtain ⟨hT,hIso⟩ := actualOrbitIsotropicCorrection_spec B hAlt U Z hU hUZ S hS
  let Y := (Z.subtype.comp T).range
  have hKer := actualOrbitDualRead_kernel B hND hAlt.isRefl U W hU hSum
  obtain ⟨hY,hYW,hCompl⟩ := actualOrbitDualSection_split B U W hWU hAlt.isRefl hW hKer T hT
  have hYi : Y≤Yᵒ[B] := by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    exact hIso g f
  exact ⟨Y,hY,hYi,hYW,hCompl,actualOrbitSection_sup_eq_originalOrthogonal B U W hUZ hKer T hT⟩

#print axioms exists_sameSliceIsotropicSupplement
end CannasHarness.Chapter28ActualSameSliceFixedDualComplement

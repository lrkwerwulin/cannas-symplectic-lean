import CannasHarness.Chapter28ActualStockCircleCharacterNativeJet
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology BigOperators Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualStockCircleCharacterNativeJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J : Type}

/-- The actual complex linear coordinate relabeling of the native
slice. In particular it neither conjugates nor changes the
normalization of any complex coordinate. -/
def actualComplexSliceReindex (e : J≃I) : (I→ℂ)≃L[ℂ](J→ℂ) where
  toFun x := fun j↦x (e j)
  invFun y := fun i↦y (e.symm i)
  left_inv x := funext fun i↦congrArg x (e.apply_symm_apply i)
  right_inv y := funext fun j↦congrArg y (e.symm_apply_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi (fun j↦continuous_apply (e j))
  continuous_invFun := continuous_pi (fun i↦continuous_apply (e.symm i))

theorem actualComplexSliceReindex_apply (e : J≃I) (x : I→ℂ) (j : J) :
    actualComplexSliceReindex e x j=x (e j) := rfl

variable [Fintype I] [Fintype J]

def actualStandardSlicePair {K : Type} [Fintype K] (x y : K→ℂ) : ℝ :=
  ∑ k,((x k).re*(y k).im-(x k).im*(y k).re)

/-- The complete actual standard symplectic tensor pairing is
preserved by the same complex-linear reindexing. -/
theorem actualComplexSliceReindex_symplectic (e : J≃I) (x y : I→ℂ) :
    actualStandardSlicePair (actualComplexSliceReindex e x) (actualComplexSliceReindex e y)=
      actualStandardSlicePair x y := by
  apply Fintype.sum_equiv e
  intro j
  rfl

def actualStandardSliceMoment {K V : Type} [Fintype K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : K→(V→L[ℝ]ℝ)) (z : K→ℂ) : V→L[ℝ]ℝ :=
  ∑ k,(-Real.pi*Complex.normSq (z k)) • n k

/-- Exact negative quadratic (the period-one book sign and π)
is preserved when the genuine primitive normals are matched. -/
theorem actualComplexSliceReindex_moment {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : J≃I) (n : I→(V→L[ℝ]ℝ)) (m : J→(V→L[ℝ]ℝ))
    (hNorm : ∀ j,m j=n (e j)) (z : I→ℂ) :
    actualStandardSliceMoment m (actualComplexSliceReindex e z)=actualStandardSliceMoment n z := by
  apply Fintype.sum_equiv e
  intro j
  rw [hNorm]
  rfl

variable {K : Type} [Fintype K]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,D)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance stockChars : ChartedSpace D T := standardCircleProductChartedSpace K

def actualComplexSliceCharacterAction {Q H : Type} [Monoid H]
    (χ : Q→H→*Circle) (g : H) (z : Q→ℂ) : Q→ℂ :=
  fun i↦(χ i g:ℂ)*z i

/-- Matching the actual primitive basis jets identifies full
characters and gives a genuinely complex linear, symplectic,
moment-matching intertwiner of the two marked diagonal slices. -/
theorem actualComplexSliceReindex_intertwines_basisJets
    {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : J≃I) (b : Basis B ℝ D)
    (χ : I→T→*Circle) (ψ : J→T→*Circle)
    (hχ : ∀ i,ContMDiff IT IC ∞ (fun g : T↦(χ i g:ℂ)))
    (hψ : ∀ j,ContMDiff IT IC ∞ (fun g : T↦(ψ j g:ℂ)))
    (hJet : ∀ j k,actualStockCircleCharacterJet (ψ j) (b k)=actualStockCircleCharacterJet (χ (e j)) (b k))
    (n : I→(V→L[ℝ]ℝ)) (m : J→(V→L[ℝ]ℝ))
    (hNorm : ∀ j,m j=n (e j)) :
    let P := actualComplexSliceReindex e
    (∀ g z, P (actualComplexSliceCharacterAction χ g z)=actualComplexSliceCharacterAction ψ g (P z)) ∧
    (∀ x y,actualStandardSlicePair (P x) (P y)=actualStandardSlicePair x y) ∧
    ∀ z,actualStandardSliceMoment m (P z)=actualStandardSliceMoment n z := by
  dsimp only
  have hEq := actualStockCircleCharacters_reindex_of_basisJets e b χ ψ hχ hψ hJet
  refine ⟨?_,actualComplexSliceReindex_symplectic e,actualComplexSliceReindex_moment e n m hNorm⟩
  intro g z
  funext j
  change (χ (e j) g:ℂ)*z (e j)=(ψ j g:ℂ)*z (e j)
  rw [hEq]

end CannasHarness.Chapter28ActualMatchedComplexSliceReindex

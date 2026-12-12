import CannasHarness.Chapter30ActualCouplingTorusPointPolynomial
import Mathlib.LinearAlgebra.Basis.Prod

/-! The actual product coordinates supply exactly one pure vertical
basis vector per moment coordinate. No marking, independence or
freeness is assumed in the density degree statement. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7300000
noncomputable section
open Set Function Module Metric Manifold
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I F : Type*} [Fintype I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
local notation "Y" => I→ℝ
local notation "H" => F×Y

theorem book_actual_torus_split_basis_marking (h : finrank ℝ H=n*2) :
    ∃ (b : Basis (PairIndex n) ℝ H) (J : Finset (PairIndex n)),
      J.card=Fintype.card I ∧ (∀ j∈J,(b j).1=0) := by
  let m := finrank ℝ F
  let a : Basis (Fin m) ℝ F := Module.finBasis ℝ F
  let b₁ : Basis I ℝ Y := Pi.basisFun ℝ I
  let b₀ : Basis (Fin m ⊕ I) ℝ H := a.prod b₁
  have hCard : Fintype.card (Fin m ⊕ I)=Fintype.card (PairIndex n) := by
    rw [← finrank_eq_card_basis b₀,h]
    simp [PairIndex]
  let e := Fintype.equivOfCardEq hCard
  let b : Basis (PairIndex n) ℝ H := b₀.reindex e
  let f : I→PairIndex n := e ∘ Sum.inr
  let J : Finset (PairIndex n) := Finset.univ.image f
  have hJ : J.card=Fintype.card I := by
    change (Finset.univ.image f).card=Fintype.card I
    simpa only [Finset.card_univ] using
      Finset.card_image_of_injective Finset.univ (e.injective.comp Sum.inr_injective)
  refine ⟨b,J,hJ,?_⟩
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  change (b₀.reindex e (e (Sum.inr i))).1=0
  rw [Basis.reindex_apply,e.symm_apply_apply]
  exact Basis.prod_apply_inr_fst a b₁ i

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  {c : ℝ}
local notation "VB" => actualNativeVectorDomainBall Y c

/-- Exact degree bound for the coefficient of the actual model in
one fixed split native tangent basis on all moment ball fibres. -/
theorem book_actual_torus_model_positive_density_degrees
    (hDim : finrank ℝ H=n*2)
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth)
    (hc : 0<c) (hΩ : (actualNativeVectorCouplingForm (A:=VB) β α).IsNondegenerate) :
    ∃ b : Basis (PairIndex n) ℝ H, ∀ z : Z,
      ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤n-Fintype.card I ∧
      ∀ t : VB,Real.sqrt (LinearMap.BilinForm.toMatrix b
        (bookNativeCouplingTensorBilin (E:=H) (actualNativeVectorCouplingForm β α (z,t)))).det=
        MvPolynomial.eval (t:Y) Q := by
  obtain ⟨b,J,hJ,hVert⟩ := book_actual_torus_split_basis_marking (I:=I) hDim
  refine ⟨b,?_⟩
  intro z
  obtain ⟨Q,hD,hV⟩ := book_actual_native_coupling_point_density_polynomial β α hα hc z b J hVert hΩ
  exact ⟨Q,hJ ▸ hD,hV⟩

#print axioms book_actual_torus_split_basis_marking
#print axioms book_actual_torus_model_positive_density_degrees
end CannasHarness.Smooth.Ch30BookCircle
